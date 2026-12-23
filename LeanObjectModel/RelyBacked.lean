/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallLiftI
public import LeanObjectModel.CallStableKeep

/-!
# The other threads' steps keeping allocator backing (ASSUMED-BACKING)

`EnvStepP.assumed` (RelySteps.lean) admits a private, exclusive rewrite of
an object that changes its extent inside the block the allocator recorded
for it: a count-1 string at capacity 8 (extent 40, block `(x, 40)`)
rewritten to capacity 1 (extent 33) is an `OtherStepP` step
(tests/LeanObjectModelTests/RelyBacked.lean, `Shrink.shrink_not_pb`), after
which the object is not `AllocBacked`. The runtime makes no such rewrite:
an object's `m_capacity` is written only when it is allocated, and its byte
size is computed from the capacity (below). This file states the variant of
the other threads' step that keeps allocator backing (`OtherStepPB`,
trusted), the seed `HeapBacked` (trusted: every nonzero-count object in
an allocator block), and the lift chain of CallLiftI.lean written once over an
arbitrary rely step `R` (`MarkSegmentR`, `MarkFailSegmentR`, `ILiftsR`,
`IEnvStepsR`, `ILiftTraceR`, `IRestartsR`, trusted: each the merged
definition with `R` for `OtherStepP A Ψ Q P hf`, checked to be a copy by
scripts/check_copies.py). The merged definitions are unchanged.

Untrusted, proved here:
- `HeapBacked σ` is carried by every `OtherStepPB` step
  (`OtherStepPB.heapBacked`);
- every `EnvStepP` step but an `assumed` one keeps backing
  (`EnvStepP.backingKept_or_assumed`);
- the chain at `R = OtherStepP A Ψ Q P hf` is the merged one
  (`iLiftsR_otherStepP` and its siblings);
- the merged lift theorems at any `R` implying `OtherStepP`
  (`IRun.iLiftsR`, `ILiftsR.fin`, `ILiftsR.trace`, `ILiftsR.run`), and
  at any `R` for a run of the call's own steps alone
  (`ILiftsR.traceIdle`).

**Why a nonzero count is an allocation** (the runtime justification of the
seed `HeapBacked`, a client's premise at a run's entry): `lean.h`
(v4.38.0-rc1) writes `m_rc = 0` for an object not stored in the heap
(`lean_set_non_heap_header`, `lean_set_non_heap_header_for_big`,
lean.h:844-857: "we don't need a reference counter for objects that are
not stored in the heap"), and the nonzero initial count `1` with
`lean_set_st_header` (lean.h:834) on memory the allocator hands out
(`lean_alloc_small_object`, `lean_alloc_ctor_memory`, `lean_alloc_object`:
lean.h:881, 1003, 1049, 1260, 1581). So a nonzero-count object is a
modelled allocation, and a view with its allocator record has one for its
lifetime (`AllocBacked` asks only some record for a constructor, a thunk
or a ref, and the record of its extent for the rest). Not covered, and
excluded by the seed: a view that omits an allocator record (a fixture's
`AllocView.ofHeap`, whose `blocks` are `[]`), and FFI code writing a
counted header on storage of its own (the stack blocks of Runtime.lean's
`AllocBacked` remarks). The header alone does not verify the out-of-line
paths (STATUS.md, ASSUMED-BACKING, names them by file and line).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **Every object live before and after a step keeps its allocator
backing** (trusted, docs/TRUST.md; ASSUMED-BACKING): an object allocated
at `x` in both states, allocator-backed before (`AllocBacked`: some block
recorded at `x` for a constructor, a thunk or a ref, the block of its
extent for the rest), is allocator-backed after. The runtime keeps it: an
object's `m_capacity` is written only when it is allocated
(`lean_alloc_array`, `lean_alloc_sarray`, `lean_alloc_string`,
lean.h:1051, 1262, 1583; a compacted copy's or a shared-common copy's into
its new object, compact.cpp:275, 287, 325, sharecommon.cpp:210); the paths
that lower an object's size (`lean_array_pop`, `lean_sarray_set_size`, a
string's in-place push) write its size, not its capacity; its byte size
is computed from its capacity (lean.h:1056, 1270, 1589); and no live
object's storage is reallocated, a constructor's block being its
allocation's for its lifetime. Of the other threads' steps (`EnvStepP`)
only an `assumed` one can break it (a private rewrite to another extent
inside the recorded block): every other step keeps it
(`EnvStepP.backingKept_or_assumed`), an in-place update keeping the
backing class and the extent (`InPlace`, `UpdateAct.rewrite`). -/
def GState.BackingKept (g g' : GState) : Prop :=
  ∀ x o o', g.V.heap x = some o → g'.V.heap x = some o' → AllocBacked g.V x o →
    AllocBacked g'.V x o'

/-- **The other threads' step keeping allocator backing** (trusted,
docs/TRUST.md; ASSUMED-BACKING): an `OtherStepP` step after which every
object live before and after it and allocator-backed before is
allocator-backed after (`GState.BackingKept`). It excludes only the
`assumed` rewrites the runtime does not make (`GState.BackingKept`'s
evidence): every other `EnvStepP` step keeps backing
(`EnvStepP.backingKept_or_assumed`). -/
structure OtherStepPB (A : AddrProfile) (Ψ : RetPolicy) (Q P : Nat → Prop) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop extends OtherStepP A Ψ Q P hf c p s s' where
  /-- Every survivor allocator-backed before is after. -/
  backed : GState.BackingKept s.g s'.g

/-- `OtherStepPB` with no slot of an object of `Q` written by the other threads (`P = ⊥`). -/
abbrev OtherStepB (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop :=
  OtherStepPB A Ψ Q (fun _ => False) hf c p s s'

/-- **A rely step** (trusted, docs/TRUST.md): a relation of the other
threads' steps, the references `c` it consumes and `p` it produces, from
and to a run state, as `GRun`'s environment steps are
(`OtherStepP A Ψ Q P hf`, `OtherStepPB A Ψ Q P hf`). -/
abbrev RelyStep : Type := (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop

/-- **The call's own `lean_mark_mt(w)` among other threads, at a rely
step `R`** (trusted, docs/TRUST.md): `MarkSegmentP` (CallLiftI.lean) with
the other threads' steps inside the segment `R`'s, in place of
`OtherStepP A Ψ Q P hf`; the call's own steps and every other clause as
there. At `R = OtherStepP A Ψ Q P hf` it is `MarkSegmentP`
(`markSegmentR_otherStepP`); at `OtherStepPB` the other threads' steps
inside the segment keep allocator backing too. -/
def MarkSegmentR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (R : RelyStep) (w : Nat)
    (reqs : List Nat) (σ τ : RunState) : Prop :=
  σ.g.CallIdle ∧ τ.g.CallIdle ∧
    (((IsScalar w ∨ ∃ o, σ.g.V.heap w = some o ∧ isUnshared o.1.rc = false) ∧ w < addrSpace ∧
        τ = σ ∧ reqs = []) ∨
      ∃ (c₀ p₀ c p c₁ p₁ : Nat → Nat) (s₀ s₁ : RunState),
        OwnStepM A Ψ Q₀ Q hf c₀ p₀ σ s₀ ∧ ¬ s₀.g.CallIdle ∧
        (∃ r ∈ s₀.g.marks, r.byCall = true ∧ r.root = w) ∧
        GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) R
          c p s₀ s₁ ∧
        OwnStepM A Ψ Q₀ Q hf c₁ p₁ s₁ τ ∧
        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)

/-- **The call's own `lean_mark_mt(w)` among other threads failing at a
worklist growth request, at a rely step `R`** (trusted, docs/TRUST.md):
`MarkFailSegmentP` (CallLiftI.lean) with the other threads' steps inside
the walk `R`'s; every other clause as there (`markFailSegmentR_otherStepP`). -/
def MarkFailSegmentR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (R : RelyStep) (w : Nat)
    (prior : List Nat) (n : Nat) (σ : RunState) (g : GState) : Prop :=
  σ.g.CallIdle ∧
    ∃ (c₀ p₀ c p : Nat → Nat) (s₀ s₁ : RunState),
      OwnStepM A Ψ Q₀ Q hf c₀ p₀ σ s₀ ∧ ¬ s₀.g.CallIdle ∧
      (∃ r ∈ s₀.g.marks, r.byCall = true ∧ r.root = w) ∧
      GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) R
        c p s₀ s₁ ∧
      MarkSplit A Q₀ s₁.g g ∧
      ∃ r ∈ g.marks, r.byCall = true ∧ r.failed = true ∧ r.reqs = prior ++ [n]

/-- **What the lift asks of each event, at a rely step `R`** (trusted,
docs/TRUST.md): `ILiftsP` (CallLiftI.lean, whose docstring gives each
clause), the other threads' change asked after every step `R` takes from
`σ` to a state at the event's view and bytes, in place of every
`OtherStepP A Ψ Q P hf` step, and each mark after every `MarkSegmentR` at
`R`; every other clause as there. At `R = OtherStepP A Ψ Q P hf` it is
`ILiftsP` (`iLiftsR_otherStepP`). A rely step narrower than `OtherStepP`
asks less of the lift: an `R` that implies `OtherStepP` lifts as `ILiftsP`
does (`ILiftsR.fin`, `ILiftsR.trace`), the other threads' steps of the
lifted run its steps. -/
def ILiftsR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (R : RelyStep) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop
  | σ, s, [] => Fin σ s
  | σ, s, .own t :: evs => σ.g.CallIdle ∧ LiftStepOK Q₀ hf G σ s t ∧
      ∀ K₂, CallStepSkips s t K₂ →
        DisciplineP Q P hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
        ILiftsR A Ψ Q₀ Q P hf R G Fin
          (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∀ c p σ', R c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      DisciplineP Q P hf σ' → σ'.Laid A hf → σ'.g.TokensOK →
        ILiftsR A Ψ Q₀ Q P hf R G Fin σ' (s.withView V rd) evs
  | σ, s, .mark w reqs V rd :: evs => σ.g.CallIdle ∧ MarkDom Q₀ σ.g.V.heap w ∧
      ∀ τ, MarkSegmentR A Ψ Q₀ Q hf R w reqs σ τ → τ.g.V = V → τ.g.rd = rd →
        DisciplineP Q P hf τ → τ.Laid A hf → τ.g.TokensOK →
          ILiftsR A Ψ Q₀ Q P hf R G Fin τ (s.withView V rd) evs
  | σ, _, .refSwap k x t :: evs => σ.g.CallIdle ∧ ¬ Q₀ x ∧ x ∉ σ.g.D ∧
      (∀ z, σ.g.L.count (.stale x z) = 0) ∧ CallAccessible hf σ x ∧
      RefSwapDom Ψ Q hf σ.mine σ k x t ∧
      (DisciplineP Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) → (σ.liftIn [] t σ.g.raw σ.g.resv).Laid A hf →
        (σ.liftIn [] t σ.g.raw σ.g.resv).g.TokensOK →
          ILiftsR A Ψ Q₀ Q P hf R G Fin (σ.liftIn [] t σ.g.raw σ.g.resv) t evs)

/-- **The other threads' steps an observed run takes, at a rely step `R`**
(trusted, docs/TRUST.md): `IEnvStepsP` (CallLiftI.lean), each other
threads' event a step `R` takes, in place of `OtherStepP A Ψ Q P hf`, and
each mark a `MarkSegmentR` at `R`; as there otherwise
(`iEnvStepsR_otherStepP`). -/
def IEnvStepsR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (R : RelyStep) :
    RunState → CallState → List CallEvent → Prop
  | _, _, [] => True
  | σ, s, .own t :: evs => ∀ K₂, CallStepSkips s t K₂ →
      DisciplineP Q P hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
      IEnvStepsR A Ψ Q₀ Q P hf R
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∃ c p σ', R c p σ σ' ∧ σ'.g.V = V ∧ σ'.g.rd = rd ∧
      (DisciplineP Q P hf σ' → σ'.Laid A hf → σ'.g.TokensOK → IEnvStepsR A Ψ Q₀ Q P hf R σ' (s.withView V rd) evs)
  | σ, s, .mark w reqs V rd :: evs => ∃ τ, MarkSegmentR A Ψ Q₀ Q hf R w reqs σ τ ∧ τ.g.V = V ∧ τ.g.rd = rd ∧
      (DisciplineP Q P hf τ → τ.Laid A hf → τ.g.TokensOK → IEnvStepsR A Ψ Q₀ Q P hf R τ (s.withView V rd) evs)
  | σ, _, .refSwap _ _ t :: evs =>
      DisciplineP Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) → (σ.liftIn [] t σ.g.raw σ.g.resv).Laid A hf →
      (σ.liftIn [] t σ.g.raw σ.g.resv).g.TokensOK →
        IEnvStepsR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs

/-- **A lifted run of an observation, at a rely step `R`** (trusted,
docs/TRUST.md): `ILiftTraceP` (CallLiftI.lean), each other threads'
event a step `R` takes to a state at its view and bytes, in place of an
`OtherStepP A Ψ Q P hf` step, and each mark a `MarkSegmentR` at `R`; the
call's own steps as there (`iLiftTraceR_otherStepP`). -/
inductive ILiftTraceR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (R : RelyStep) :
    RunState → CallState → List CallEvent → RunState → Prop
  | nil (σ : RunState) (s : CallState) : ILiftTraceR A Ψ Q₀ Q P hf R σ s [] σ
  | own {σ τ : RunState} {s t : CallState} {evs : List CallEvent} {K₂ : List InFlight}
      {c p : Nat → Nat} :
      CallStepSkips s t K₂ →
      GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      ILiftTraceR A Ψ Q₀ Q P hf R
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs τ →
      ILiftTraceR A Ψ Q₀ Q P hf R σ s (.own t :: evs) τ
  | env {σ σ' τ : RunState} {s : CallState} {V : AllocView} {rd : ByteReader}
      {evs : List CallEvent} {c p : Nat → Nat} :
      R c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      ILiftTraceR A Ψ Q₀ Q P hf R σ' (s.withView V rd) evs τ →
      ILiftTraceR A Ψ Q₀ Q P hf R σ s (.env V rd :: evs) τ
  | mark {σ σ' τ : RunState} {s : CallState} {w : Nat} {reqs : List Nat} {V : AllocView}
      {rd : ByteReader}
      {evs : List CallEvent} :
      MarkSegmentR A Ψ Q₀ Q hf R w reqs σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      ILiftTraceR A Ψ Q₀ Q P hf R σ' (s.withView V rd) evs τ →
      ILiftTraceR A Ψ Q₀ Q P hf R σ s (.mark w reqs V rd :: evs) τ
  | refSwap {σ τ : RunState} {s t : CallState} {k : RefOp} {x : Nat} {evs : List CallEvent}
      {c p : Nat → Nat}
      {o : Obj} {b : ObjBody} :
      OwnRefx A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o b →
      (∃ size v v', o.2 = .sealed .ref size [v] ∧ b = .sealed .ref size [v'] ∧ k.Words v v') →
      ILiftTraceR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ →
      ILiftTraceR A Ψ Q₀ Q P hf R σ s (.refSwap k x t :: evs) τ
  | refSwapUpd {σ τ : RunState} {s t : CallState} {k : RefOp} {x : Nat} {evs : List CallEvent}
      {c p : Nat → Nat} {o o' : Obj} :
      OwnRefUpd A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o o' →
      (∃ size v v', o.2 = .sealed .ref size [v] ∧ o'.2 = .sealed .ref size [v'] ∧ k.Words v v') →
      ILiftTraceR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ →
      ILiftTraceR A Ψ Q₀ Q P hf R σ s (.refSwap k x t :: evs) τ

/-- **What the lift asks after each other threads' change, and at the
end, at a rely step `R`** (trusted, docs/TRUST.md): `IRestartsP`
(CallLiftI.lean, whose docstring gives each clause), each restart asked
after every step `R` takes, in place of every `OtherStepP A Ψ Q P hf`
step, and after every `MarkSegmentR` at `R`; every other clause as there
(`iRestartsR_otherStepP`). At `R = OtherStepPB A Ψ Q P hf` a restart is
asked only after a step that keeps allocator backing, so a client
carries `HeapBacked` across the other threads' steps
(`OtherStepPB.heapBacked`); across the call's own steps it is
IRUN-BUILD-1's (`CallStep.backed`). -/
def IRestartsR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (R : RelyStep) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop
  | σ, s, [] => Fin σ s
  | σ, s, .own t :: evs => ∀ K₂, CallStepSkips s t K₂ →
      DisciplineP Q P hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
      IRestartsR A Ψ Q₀ Q P hf R G Fin
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∀ c p σ', R c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      DisciplineP Q P hf σ' → σ'.Laid A hf → σ'.g.TokensOK → σ'.At (s.withView V rd) →
        (∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ' (s.withView V rd)) ∧
          IRestartsR A Ψ Q₀ Q P hf R G Fin σ' (s.withView V rd) evs
  | σ, s, .mark w reqs V rd :: evs => MarkDom Q₀ σ.g.V.heap w ∧
      ∀ τ, MarkSegmentR A Ψ Q₀ Q hf R w reqs σ τ → τ.g.V = V → τ.g.rd = rd →
        DisciplineP Q P hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At (s.withView V rd) →
          (∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G τ (s.withView V rd)) ∧
            IRestartsR A Ψ Q₀ Q P hf R G Fin τ (s.withView V rd) evs
  | σ, s, .refSwap k x t :: evs => ¬ Q₀ x ∧
      (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D) ∧
      RefSwapDom Ψ Q hf s.held σ k x t ∧
      (DisciplineP Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) → (σ.liftIn [] t σ.g.raw σ.g.resv).Laid A hf →
        (σ.liftIn [] t σ.g.raw σ.g.resv).g.TokensOK → (σ.liftIn [] t σ.g.raw σ.g.resv).At t →
          (∀ t' evs', evs = .own t' :: evs' → LiftAt Q₀ hf G (σ.liftIn [] t σ.g.raw σ.g.resv) t) ∧
            IRestartsR A Ψ Q₀ Q P hf R G Fin (σ.liftIn [] t σ.g.raw σ.g.resv) t evs)

/-- **A heap backed by its allocator records** (trusted, docs/TRUST.md;
ASSUMED-BACKING): every object at a nonzero count is allocator-backed
(`AllocBacked`), that is, lies in an allocator block the view records.
The seed a client asks at a run's entry (this file's module docstring
gives the runtime justification); it excludes a view without an
allocator record (a fixture's `AllocView.ofHeap`) and FFI code writing a
counted header on storage of its own. Carried by every `OtherStepPB`
step (`OtherStepPB.heapBacked`). -/
def HeapBacked (σ : RunState) : Prop :=
  ∀ c o, σ.g.V.heap c = some o → o.1.rc ≠ 0 → AllocBacked σ.g.V c o

/-! ## Not trusted: the chain's structure, its instance at `OtherStepP`

Below, nothing is trusted (docs/TRUST.md, *Not trusted*). -/

theorem GState.BackingKept.refl (g : GState) : g.BackingKept g :=
  fun x o o' ho ho' hb => by rw [ho] at ho'; cases ho'; exact hb

/-- Whether `AllocBacked` asks some block at an object's address (a
constructor, a thunk, a ref: `true`) or the block of its extent (`false`). -/
def ObjBody.someBlock : ObjBody → Bool
  | .ctor .. | .sealed .thunk .. | .sealed .ref .. => true
  | _ => false

theorem allocBacked_iff {V : AllocView} {c : Nat} {o : Obj} :
    AllocBacked V c o ↔ if o.2.someBlock then ∃ n, (c, n) ∈ V.blocks else (c, o.extent) ∈ V.blocks := by
  obtain ⟨hd, b⟩ := o
  cases b with
  | sealed k _ _ => cases k <;> simp [AllocBacked, ObjBody.someBlock]
  | _ => simp [AllocBacked, ObjBody.someBlock]

/-- **Backing kept by the blocks and each survivor's extent and backing
class**: a step that keeps the allocator records, each survivor keeping
its extent and whether `AllocBacked` asks some block of it
(`ObjBody.someBlock`), keeps backing. -/
theorem GState.BackingKept.of_blocks_extent {g g' : GState} (hb : g'.V.blocks = g.V.blocks)
    (he : ∀ x o o', g.V.heap x = some o → g'.V.heap x = some o' →
      o'.extent = o.extent ∧ o'.2.someBlock = o.2.someBlock) :
    g.BackingKept g' := by
  intro x o o' ho ho' h
  obtain ⟨e1, e2⟩ := he x o o' ho ho'
  rw [allocBacked_iff] at h ⊢
  rw [e1, e2, hb]; exact h

/-- An `OtherStepPB` step is an `OtherStepP` one. -/
theorem OtherStepPB.otherStepP {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepPB A Ψ Q P hf c p s s') : OtherStepP A Ψ Q P hf c p s s' :=
  h.toOtherStepP

section Chain

variable {Q₀ Q P : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {Fin : RunState → CallState → Prop}
  {R R' : RelyStep}

/-- A mark segment at a rely step is one at a wider one. -/
theorem MarkSegmentR.mono (hR : ∀ c p σ σ', R c p σ σ' → R' c p σ σ') {w : Nat} {reqs : List Nat}
    {σ τ : RunState} (h : MarkSegmentR A Ψ Q₀ Q hf R w reqs σ τ) :
    MarkSegmentR A Ψ Q₀ Q hf R' w reqs σ τ := by
  obtain ⟨h1, h2, h3 | ⟨c₀, p₀, c, p, c₁, p₁, s₀, s₁, a, b, d, e, f, g⟩⟩ := h
  · exact ⟨h1, h2, .inl h3⟩
  · exact ⟨h1, h2, .inr ⟨c₀, p₀, c, p, c₁, p₁, s₀, s₁, a, b, d, e.mono (fun _ _ _ _ h => h) hR, f, g⟩⟩

/-- A failing mark segment at a rely step is one at a wider one. -/
theorem MarkFailSegmentR.mono (hR : ∀ c p σ σ', R c p σ σ' → R' c p σ σ') {w : Nat}
    {prior : List Nat} {n : Nat} {σ : RunState} {g : GState}
    (h : MarkFailSegmentR A Ψ Q₀ Q hf R w prior n σ g) :
    MarkFailSegmentR A Ψ Q₀ Q hf R' w prior n σ g := by
  obtain ⟨h1, c₀, p₀, c, p, s₀, s₁, a, b, d, e, f⟩ := h
  exact ⟨h1, c₀, p₀, c, p, s₀, s₁, a, b, d, e.mono (fun _ _ _ _ h => h) hR, f⟩

/-- `MarkSegmentR` at `OtherStepP A Ψ Q P hf` is `MarkSegmentP`. -/
theorem markSegmentR_otherStepP {w : Nat} {reqs : List Nat} {σ τ : RunState} :
    MarkSegmentR A Ψ Q₀ Q hf (OtherStepP A Ψ Q P hf) w reqs σ τ = MarkSegmentP A Ψ Q₀ Q P hf w reqs σ τ :=
  rfl

/-- `MarkFailSegmentR` at `OtherStepP A Ψ Q P hf` is `MarkFailSegmentP`. -/
theorem markFailSegmentR_otherStepP {w : Nat} {prior : List Nat} {n : Nat} {σ : RunState}
    {g : GState} :
    MarkFailSegmentR A Ψ Q₀ Q hf (OtherStepP A Ψ Q P hf) w prior n σ g =
      MarkFailSegmentP A Ψ Q₀ Q P hf w prior n σ g :=
  rfl

/-- A mark segment at a rely step implying `OtherStepP` is a `MarkSegmentP`. -/
theorem MarkSegmentR.toP (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q P hf c p σ σ') {w : Nat}
    {reqs : List Nat} {σ τ : RunState} (h : MarkSegmentR A Ψ Q₀ Q hf R w reqs σ τ) :
    MarkSegmentP A Ψ Q₀ Q P hf w reqs σ τ :=
  h.mono hR

/-- A failing mark segment at a rely step implying `OtherStepP` is a `MarkFailSegmentP`. -/
theorem MarkFailSegmentR.toP (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q P hf c p σ σ')
    {w : Nat} {prior : List Nat} {n : Nat} {σ : RunState} {g : GState}
    (h : MarkFailSegmentR A Ψ Q₀ Q hf R w prior n σ g) :
    MarkFailSegmentP A Ψ Q₀ Q P hf w prior n σ g :=
  h.mono hR

/-- **A mark segment at a rely step is a run of the call's own steps and
that rely's** (`MarkSegmentP.grun`). -/
theorem MarkSegmentR.grun {w : Nat} {reqs : List Nat} {σ τ : RunState}
    (h : MarkSegmentR A Ψ Q₀ Q hf R w reqs σ τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) R c p σ τ := by
  obtain ⟨-, -, ⟨-, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, hst, -, -, hrun, hfin, -⟩⟩ := h
  · exact ⟨_, _, .done _⟩
  · exact ⟨_, _, .own hst ((hrun.mono (fun _ _ _ _ h => h.1) fun _ _ _ _ h => h).append
      (.own hfin (.done _)))⟩

/-- **A lifted run at a rely step is a run of the call's own steps and
that rely's** (`ILiftTraceP.grun`). -/
theorem ILiftTraceR.grun {σ τ : RunState} {s : CallState} {evs : List CallEvent}
    (h : ILiftTraceR A Ψ Q₀ Q P hf R σ s evs τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) R c p σ τ := by
  induction h with
  | nil σ _ => exact ⟨_, _, .done σ⟩
  | own _ hr _ ih =>
    obtain ⟨c, p, hr'⟩ := ih
    exact ⟨_, _, (hr.mono (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim).append hr'⟩
  | env hO _ _ _ ih => obtain ⟨c, p, hr'⟩ := ih; exact ⟨_, _, .env hO hr'⟩
  | mark hS _ _ _ ih =>
    obtain ⟨c, p, hr'⟩ := ih
    obtain ⟨_, _, hr⟩ := MarkSegmentR.grun hS
    exact ⟨_, _, hr.append hr'⟩
  | refSwap hs _ _ ih => obtain ⟨c, p, hr'⟩ := ih; exact ⟨_, _, .own (.refx hs) hr'⟩
  | refSwapUpd hs _ _ ih => obtain ⟨c, p, hr'⟩ := ih; exact ⟨_, _, .own hs.ownStepM hr'⟩

/-- A lifted run at a rely step is one at a wider one. -/
theorem ILiftTraceR.mono (hR : ∀ c p σ σ', R c p σ σ' → R' c p σ σ') {σ τ : RunState}
    {s : CallState} {evs : List CallEvent} (h : ILiftTraceR A Ψ Q₀ Q P hf R σ s evs τ) :
    ILiftTraceR A Ψ Q₀ Q P hf R' σ s evs τ := by
  induction h with
  | nil σ s => exact .nil σ s
  | own hk hr _ ih => exact .own hk hr ih
  | env hO hV hrd _ ih => exact .env (hR _ _ _ _ hO) hV hrd ih
  | mark hS hV hrd _ ih => exact .mark (hS.mono hR) hV hrd ih
  | refSwap hx hw _ ih => exact .refSwap hx hw ih
  | refSwapUpd hx hw _ ih => exact .refSwapUpd hx hw ih

/-- **A lifted run at a rely step implying `OtherStepP` is an
`ILiftTraceP`**: its other threads' steps are `OtherStepP` ones. -/
theorem ILiftTraceR.toP (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q P hf c p σ σ')
    {σ τ : RunState} {s : CallState} {evs : List CallEvent}
    (h : ILiftTraceR A Ψ Q₀ Q P hf R σ s evs τ) : ILiftTraceP A Ψ Q₀ Q P hf σ s evs τ := by
  induction h with
  | nil σ s => exact .nil σ s
  | own hk hr _ ih => exact .own hk hr ih
  | env hO hV hrd _ ih => exact .env (hR _ _ _ _ hO) hV hrd ih
  | mark hS hV hrd _ ih => exact .mark (hS.toP hR) hV hrd ih
  | refSwap hx hw _ ih => exact .refSwap hx hw ih
  | refSwapUpd hx hw _ ih => exact .refSwapUpd hx hw ih

/-- An `ILiftTraceP` is an `ILiftTraceR` at `OtherStepP A Ψ Q P hf`. -/
theorem ILiftTraceP.toR {σ τ : RunState} {s : CallState} {evs : List CallEvent}
    (h : ILiftTraceP A Ψ Q₀ Q P hf σ s evs τ) :
    ILiftTraceR A Ψ Q₀ Q P hf (OtherStepP A Ψ Q P hf) σ s evs τ := by
  induction h with
  | nil σ s => exact .nil σ s
  | own hk hr _ ih => exact .own hk hr ih
  | env hO hV hrd _ ih => exact .env hO hV hrd ih
  | mark hS hV hrd _ ih => exact .mark hS hV hrd ih
  | refSwap hx hw _ ih => exact .refSwap hx hw ih
  | refSwapUpd hx hw _ ih => exact .refSwapUpd hx hw ih

/-- `ILiftTraceR` at `OtherStepP A Ψ Q P hf` is `ILiftTraceP`. -/
theorem iLiftTraceR_otherStepP {σ τ : RunState} {s : CallState} {evs : List CallEvent} :
    ILiftTraceR A Ψ Q₀ Q P hf (OtherStepP A Ψ Q P hf) σ s evs τ ↔ ILiftTraceP A Ψ Q₀ Q P hf σ s evs τ :=
  ⟨ILiftTraceR.toP fun _ _ _ _ h => h, ILiftTraceP.toR⟩

/-- **What the lift asks at a rely step is asked at a narrower one**: a
narrower rely asks the other threads' change after fewer steps. -/
theorem ILiftsR.anti (hR : ∀ c p σ σ', R c p σ σ' → R' c p σ σ') :
    ∀ (evs : List CallEvent) (σ : RunState) (s : CallState),
      ILiftsR A Ψ Q₀ Q P hf R' G Fin σ s evs → ILiftsR A Ψ Q₀ Q P hf R G Fin σ s evs
  | [], _, _, h => h
  | .own _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, fun K hk hd hl ht => ILiftsR.anti hR evs _ _ (h.2.2 K hk hd hl ht)⟩
  | .env _ _ :: evs, _, _, h => fun c p σ' hO hV hrd hd hl ht =>
    ILiftsR.anti hR evs _ _ (h c p σ' (hR _ _ _ _ hO) hV hrd hd hl ht)
  | .mark _ _ _ _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, fun τ hS hV hrd hd hl ht => ILiftsR.anti hR evs _ _ (h.2.2 τ (hS.mono hR) hV hrd hd hl ht)⟩
  | .refSwap _ _ _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      fun hd hl ht => ILiftsR.anti hR evs _ _ (h.2.2.2.2.2.2 hd hl ht)⟩

/-- **The other threads' steps of an observation at a rely step are at a
wider one.** -/
theorem IEnvStepsR.mono (hR : ∀ c p σ σ', R c p σ σ' → R' c p σ σ') :
    ∀ (evs : List CallEvent) (σ : RunState) (s : CallState),
      IEnvStepsR A Ψ Q₀ Q P hf R σ s evs → IEnvStepsR A Ψ Q₀ Q P hf R' σ s evs
  | [], _, _, h => h
  | .own _ :: evs, _, _, h => fun K hk hd hl ht => IEnvStepsR.mono hR evs _ _ (h K hk hd hl ht)
  | .env _ _ :: evs, _, _, h => by
    obtain ⟨c, p, σ', hO, hV, hrd, hE⟩ := h
    exact ⟨c, p, σ', hR _ _ _ _ hO, hV, hrd, fun hd hl ht => IEnvStepsR.mono hR evs _ _ (hE hd hl ht)⟩
  | .mark _ _ _ _ :: evs, _, _, h => by
    obtain ⟨τ, hS, hV, hrd, hE⟩ := h
    exact ⟨τ, hS.mono hR, hV, hrd, fun hd hl ht => IEnvStepsR.mono hR evs _ _ (hE hd hl ht)⟩
  | .refSwap _ _ _ :: evs, _, _, h => fun hd hl ht => IEnvStepsR.mono hR evs _ _ (h hd hl ht)

/-- **What the restarts ask at a rely step is asked at a narrower one.** -/
theorem IRestartsR.anti (hR : ∀ c p σ σ', R c p σ σ' → R' c p σ σ') :
    ∀ (evs : List CallEvent) (σ : RunState) (s : CallState),
      IRestartsR A Ψ Q₀ Q P hf R' G Fin σ s evs → IRestartsR A Ψ Q₀ Q P hf R G Fin σ s evs
  | [], _, _, h => h
  | .own _ :: evs, _, _, h => fun K hk hd hl ht => IRestartsR.anti hR evs _ _ (h K hk hd hl ht)
  | .env _ _ :: evs, _, _, h => fun c p σ' hO hV hrd hd hl ht hA =>
    ⟨(h c p σ' (hR _ _ _ _ hO) hV hrd hd hl ht hA).1,
      IRestartsR.anti hR evs _ _ (h c p σ' (hR _ _ _ _ hO) hV hrd hd hl ht hA).2⟩
  | .mark _ _ _ _ :: evs, _, _, h =>
    ⟨h.1, fun τ hS hV hrd hd hl ht hA =>
      ⟨(h.2 τ (hS.mono hR) hV hrd hd hl ht hA).1,
        IRestartsR.anti hR evs _ _ (h.2 τ (hS.mono hR) hV hrd hd hl ht hA).2⟩⟩
  | .refSwap _ _ _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, h.2.2.1, fun hd hl ht hA =>
      ⟨(h.2.2.2 hd hl ht hA).1, IRestartsR.anti hR evs _ _ (h.2.2.2 hd hl ht hA).2⟩⟩

/-- `ILiftsR` at `OtherStepP A Ψ Q P hf` is `ILiftsP`. -/
theorem iLiftsR_otherStepP :
    ∀ (evs : List CallEvent) (σ : RunState) (s : CallState),
      ILiftsR A Ψ Q₀ Q P hf (OtherStepP A Ψ Q P hf) G Fin σ s evs = ILiftsP A Ψ Q₀ Q P hf G Fin σ s evs
  | [], _, _ => by simp only [ILiftsR, ILiftsP]
  | .own _ :: evs, _, _ => by simp only [ILiftsR, ILiftsP, iLiftsR_otherStepP evs]
  | .env _ _ :: evs, _, _ => by simp only [ILiftsR, ILiftsP, iLiftsR_otherStepP evs]
  | .mark _ _ _ _ :: evs, _, _ => by
    simp only [ILiftsR, ILiftsP, iLiftsR_otherStepP evs, markSegmentR_otherStepP]
  | .refSwap _ _ _ :: evs, _, _ => by simp only [ILiftsR, ILiftsP, iLiftsR_otherStepP evs]

/-- `IEnvStepsR` at `OtherStepP A Ψ Q P hf` is `IEnvStepsP`. -/
theorem iEnvStepsR_otherStepP :
    ∀ (evs : List CallEvent) (σ : RunState) (s : CallState),
      IEnvStepsR A Ψ Q₀ Q P hf (OtherStepP A Ψ Q P hf) σ s evs = IEnvStepsP A Ψ Q₀ Q P hf σ s evs
  | [], _, _ => by simp only [IEnvStepsR, IEnvStepsP]
  | .own _ :: evs, _, _ => by simp only [IEnvStepsR, IEnvStepsP, iEnvStepsR_otherStepP evs]
  | .env _ _ :: evs, _, _ => by simp only [IEnvStepsR, IEnvStepsP, iEnvStepsR_otherStepP evs]
  | .mark _ _ _ _ :: evs, _, _ => by
    simp only [IEnvStepsR, IEnvStepsP, iEnvStepsR_otherStepP evs, markSegmentR_otherStepP]
  | .refSwap _ _ _ :: evs, _, _ => by simp only [IEnvStepsR, IEnvStepsP, iEnvStepsR_otherStepP evs]

/-- `IRestartsR` at `OtherStepP A Ψ Q P hf` is `IRestartsP`. -/
theorem iRestartsR_otherStepP :
    ∀ (evs : List CallEvent) (σ : RunState) (s : CallState),
      IRestartsR A Ψ Q₀ Q P hf (OtherStepP A Ψ Q P hf) G Fin σ s evs = IRestartsP A Ψ Q₀ Q P hf G Fin σ s evs
  | [], _, _ => by simp only [IRestartsR, IRestartsP]
  | .own _ :: evs, _, _ => by simp only [IRestartsR, IRestartsP, iRestartsR_otherStepP evs]
  | .env _ _ :: evs, _, _ => by simp only [IRestartsR, IRestartsP, iRestartsR_otherStepP evs]
  | .mark _ _ _ _ :: evs, _, _ => by
    simp only [IRestartsR, IRestartsP, iRestartsR_otherStepP evs, markSegmentR_otherStepP]
  | .refSwap _ _ _ :: evs, _, _ => by simp only [IRestartsR, IRestartsP, iRestartsR_otherStepP evs]

end Chain

/-! ## The merged lift theorems at a rely step implying `OtherStepP`

`ILiftsP.fin`, `ILiftsP.trace`, `ILiftsP.traceIdle`, `ILiftsP.run`,
`IRun.iLifts_inP` and `IRun.iLiftsP` (CallLiftI.lean), at a rely step `R`
each of whose steps is an `OtherStepP` one (`hR`; `ILiftsR.traceIdle`,
whose run has no other threads' step, at any `R`): the same proofs, the
facts of each other threads' step read from its `OtherStepP` image, and
of each mark segment from its `MarkSegmentP` image (`MarkSegmentR.toP`),
the lifted run built from the `R` witnesses. -/

section Lift

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {G : Nat → Prop}
  {Fin : RunState → CallState → Prop} {R : RelyStep}

theorem ILiftsR.fin {Pw : Nat → Prop} (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ') (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    ∀ {σ τ : RunState}, ILiftsR A Ψ Q₀ Q Pw hf R G Fin σ s evs → ILiftTraceR A Ψ Q₀ Q Pw hf R σ s evs τ →
      σ.At s → DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK → τ.At u ∧ Fin τ u := by
  induction h with
  | nil s => intro σ τ hI htr hA _ _ _; cases htr; exact ⟨hA, hI⟩
  | @own s t u evs hs _ ih =>
    intro σ τ hI htr hA hd hl ht
    obtain ⟨-, -, hk⟩ := hI
    cases htr with
    | own hS hr₀ htr =>
    have hr := hr₀.mono (env' := OtherStepP A Ψ Q Pw hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
    have hd₁ := (hr.callMutP hd hQ₀ hM).1
    have hl₁ := hr.laidMutP hd hQ₀ hM hl
    have ht₁ := hr.tokensMutP hd hQ₀ hM hl ht
    exact ih (hk _ hS hd₁ hl₁ ht₁) htr (hA.liftIn_next hnd) hd₁ hl₁ ht₁
  | @env s u V rd evs _ ih =>
    intro σ τ hI htr hA hd hl ht
    cases htr with
    | @env _ σ' _ _ _ _ _ c p hO hV hrd htr =>
    have hO' := hR _ _ _ _ hO
    have hd' := (hO'.discipline hd).2.1
    have hl' := OtherStepP.laid hO' hd hl
    have ht' := hO'.1.tokens hl ht
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO'.mine_eq]; exact hA.mine, by rw [hO'.mineTok_eq]; exact hA.mineTok,
        fun b hb => (OtherStepP.tok_mem hO' ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (OtherStepP.tok_mem hO' ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    exact ih (hI c p σ' hO hV hrd hd' hl' ht') htr hA' hd' hl' ht'
  | @mark s u w reqs V rd evs _ _ _ _ _ _ ih =>
    intro σ τ hI htr hA hd hl ht
    cases htr with
    | @mark _ σ' _ _ _ _ _ _ _ hS hV hrd htr =>
    obtain ⟨c, p, hr⟩ := MarkSegmentP.grun (hS.toP hR)
    have hd' := (hr.callMutP hd hQ₀ hM).1
    have hl' := hr.laidMutP hd hQ₀ hM hl
    have ht' := hr.tokensMutP hd hQ₀ hM hl ht
    exact ih (hI.2.2 σ' hS hV hrd hd' hl' ht') htr (MarkSegmentP.at (hS.toP hR) hA hV hrd) hd' hl' ht'
  | @refSwap s t u k x evs hs _ ih =>
    intro σ τ hI htr hA hd hl ht
    have hgo : ∀ {c p : Nat → Nat},
        GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) →
        ILiftTraceR A Ψ Q₀ Q Pw hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ → _ := fun hr htr => by
      have hd' := (hr.callMutP hd hQ₀ hM).1
      have hl' := hr.laidMutP hd hQ₀ hM hl
      have ht' := hr.tokensMutP hd hQ₀ hM hl ht
      obtain ⟨e1, e2⟩ := hs.lists
      exact ih (hI.2.2.2.2.2.2 hd' hl' ht') htr (hA.liftIn_same e1 e2) hd' hl' ht'
    cases htr with
    | refSwap hst _ htr => exact hgo (.own (.refx hst) (.done _)) htr
    | refSwapUpd hst _ htr => exact hgo (.own hst.ownStepM (.done _)) htr

theorem ILiftsR.trace {Pw : Nat → Prop} (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ') (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    ∀ {σ : RunState}, ILiftsR A Ψ Q₀ Q Pw hf R G Fin σ s evs → IEnvStepsR A Ψ Q₀ Q Pw hf R σ s evs → σ.At s →
      DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK → ∃ τ, ILiftTraceR A Ψ Q₀ Q Pw hf R σ s evs τ := by
  induction h with
  | nil s => exact fun _ _ _ _ _ _ => ⟨_, .nil _ _⟩
  | @own s t u evs hs _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨hidle, hdom, hk⟩ := hI
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
    obtain ⟨K₂, hS, c, p, hr⟩ := CallStep.liftOwnInP (Q := Q₀) (hf := hf) (κ := σ) (K := [])
      hidle hA.raw hA.resv hA.nodup hs (by rw [e]; exact hd.mono hQ₀) (by rw [e]; exact hl) ht₀
      (by rw [e]; exact hdom)
    have hr₀ := hr (Qm := Q) (env := fun _ _ _ _ => False)
    rw [e, List.nil_append] at hr₀
    have hr' := hr₀.mono (env' := OtherStepP A Ψ Q Pw hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
    have hd₁ := (hr'.callMutP hd hQ₀ hM).1
    have hl₁ := hr'.laidMutP hd hQ₀ hM hl
    have ht₁ := hr'.tokensMutP hd hQ₀ hM hl ht
    obtain ⟨τ, htr⟩ := ih (hk K₂ hS hd₁ hl₁ ht₁) (hE K₂ hS hd₁ hl₁ ht₁) (hA.liftIn_next hnd) hd₁ hl₁ ht₁
    exact ⟨τ, .own hS hr₀ htr⟩
  | @env s u V rd evs _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨c, p, σ', hO, hV, hrd, hE'⟩ := hE
    have hO' := hR _ _ _ _ hO
    have hd' := (hO'.discipline hd).2.1
    have hl' := OtherStepP.laid hO' hd hl
    have ht' := hO'.1.tokens hl ht
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO'.mine_eq]; exact hA.mine, by rw [hO'.mineTok_eq]; exact hA.mineTok,
        fun b hb => (OtherStepP.tok_mem hO' ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (OtherStepP.tok_mem hO' ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    obtain ⟨τ, htr⟩ := ih (hI c p σ' hO hV hrd hd' hl' ht') (hE' hd' hl' ht') hA' hd' hl' ht'
    exact ⟨τ, .env hO hV hrd htr⟩
  | @mark s u w reqs V rd evs _ _ _ _ _ _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨σ', hS, hV, hrd, hE'⟩ := hE
    obtain ⟨c, p, hr⟩ := MarkSegmentP.grun (hS.toP hR)
    have hd' := (hr.callMutP hd hQ₀ hM).1
    have hl' := hr.laidMutP hd hQ₀ hM hl
    have ht' := hr.tokensMutP hd hQ₀ hM hl ht
    obtain ⟨τ, htr⟩ := ih (hI.2.2 σ' hS hV hrd hd' hl' ht') (hE' hd' hl' ht') (MarkSegmentP.at (hS.toP hR) hA hV hrd) hd' hl' ht'
    exact ⟨τ, .mark hS hV hrd htr⟩
  | @refSwap s t u k x evs hs _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨hidle, hnQ, hnD, hst, hreach, hdom, hk⟩ := hI
    have hgo : ∀ {c p : Nat → Nat},
        GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) →
        ∃ τ, ILiftTraceR A Ψ Q₀ Q Pw hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ := fun hr => by
      have hd' := (hr.callMutP hd hQ₀ hM).1
      have hl' := hr.laidMutP hd hQ₀ hM hl
      have ht' := hr.tokensMutP hd hQ₀ hM hl ht
      obtain ⟨e1, e2⟩ := hs.lists
      exact ih (hk hd' hl' ht') (hE hd' hl' ht') (hA.liftIn_same e1 e2) hd' hl' ht'
    obtain ⟨o, b, ho, hb⟩ := hs.heap
    rw [← hA.view] at ho
    rcases Int.lt_or_le 0 o.1.rc with hrc' | hrc
    · -- the single-threaded path: the call's own in-place store into the ref (`OwnRefUpd`)
      obtain ⟨hauth, hkeep⟩ := (hdom o b ho hb).2 hrc'
      obtain ⟨c, p, o', hupd, hwk⟩ := hs.ownRefUpdP hA hd hidle hnQ hnD hst hreach ho hrc'
        (fun b' hb' => by
          have e : b = b' := congrArg Prod.snd (Option.some.inj (hb.symm.trans hb'))
          subst e; exact hauth) hkeep
      obtain ⟨τ, htr⟩ := hgo (.own hupd.ownStepM (.done _))
      exact ⟨τ, .refSwapUpd hupd hwk htr⟩
    · -- the atomic path: the call's own exchange of the ref (`OwnRefx`)
      have hok : ∀ o' b', σ.g.V.heap x = some o' → t.view.heap x = some (o'.1, b') →
          RefSwapOK Ψ Q hf (fun y => b'.refs.count y) σ.g x o' b' := fun o' b' ho' hb' => by
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        exact ((hdom o b' ho hb').1 hrc).1
      obtain ⟨o', b', hstep, hwk⟩ :=
        hs.ownStepPutP hA hd hl hidle hnQ hnD hst hreach hok ((hdom o b ho hb).1 hrc).2
      obtain ⟨τ, htr⟩ := hgo (.own (.refx hstep) (.done _))
      exact ⟨τ, .refSwap hstep hwk htr⟩

theorem ILiftsR.traceIdle {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    ∀ {tr : List CallState} {s u : CallState}, IRun E G s (tr.map .own) u →
    ∀ {σ : RunState}, ILiftsR A Ψ Q₀ Q Pw hf R G Fin σ s (tr.map .own) → σ.At s →
      DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK →
      ∃ τ, ILiftTraceR A Ψ Q₀ Q Pw hf R σ s (tr.map .own) τ ∧ ∃ c p,
        GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
          (fun _ _ _ _ => False) c p σ τ
  | [], _, _, _, σ, _, _, _, _, _ => ⟨σ, .nil _ _, _, _, .done σ⟩
  | _ :: _, s, _, h, σ, hI, hA, hd, hl, ht => by
    cases h with
    | own hs hrest =>
      obtain ⟨hidle, hdom, hk⟩ := hI
      have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
      have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
      obtain ⟨K₂, hS, c, p, hr⟩ := CallStep.liftOwnInIdleP (Q := Q₀) (hf := hf) (κ := σ) (K := [])
        hidle hA.raw hA.resv hA.nodup hs (by rw [e]; exact hd.mono hQ₀) (by rw [e]; exact hl) ht₀
        (by rw [e]; exact hdom)
      have hr₀ := hr (Qm := Q) (env := fun _ _ _ _ => False)
      rw [e, List.nil_append] at hr₀
      have hr' := hr₀.ofIdle.mono (env' := OtherStepP A Ψ Q Pw hf) (fun _ _ _ _ h => h)
        fun _ _ _ _ h => h.elim
      have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
      have hd₁ := (hr'.callMutP hd hQ₀ hM).1
      have hl₁ := hr'.laidMutP hd hQ₀ hM hl
      have ht₁ := hr'.tokensMutP hd hQ₀ hM hl ht
      obtain ⟨τ, htr, c', p', hrun⟩ :=
        ILiftsR.traceIdle hQ₀ hM hrest (hk K₂ hS hd₁ hl₁ ht₁) (hA.liftIn_next hnd) hd₁ hl₁ ht₁
      exact ⟨τ, .own hS hr₀.ofIdle htr, _, _, hr₀.append hrun⟩

theorem ILiftsR.run {Pw : Nat → Prop} (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ') (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u)
    {σ : RunState} (hI : ILiftsR A Ψ Q₀ Q Pw hf R G Fin σ s evs) (hE : IEnvStepsR A Ψ Q₀ Q Pw hf R σ s evs)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK) :
    ∃ c p τ, GRun (OwnStepM A Ψ Q₀ Q hf) R c p σ τ ∧ τ.At u ∧ Fin τ u := by
  obtain ⟨τ, htr⟩ := ILiftsR.trace hR hQ₀ hM h hI hE hA hd hl ht
  obtain ⟨c, p, hr⟩ := htr.grun
  exact ⟨c, p, τ, hr, ILiftsR.fin hR hQ₀ hM h hI htr hA hd hl ht⟩

theorem IRun.iLiftsR_in {Pw : Nat → Prop} (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ') (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) :
    ∀ {κ : RunState} {K : List InFlight} {Rr Rv : List (Nat × Nat)},
      ((∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → κ.g.CallIdle) →
      (κ.liftIn K s Rr Rv).At s → DisciplineP Q Pw hf (κ.liftIn K s Rr Rv) →
      (κ.liftIn K s Rr Rv).g.TokensOK → ((∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1) →
      (∀ t evs', evs = .own t :: evs' →
        CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K ∧
        CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s ∧ s.ReadsLaid A G [] ∧
        (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) ∧
        (∀ c, s.Reads G c → Q₀ c → ∀ o, s.view.heap c = some o → o.1.rc = 0)) →
      IRestartsR A Ψ Q₀ Q Pw hf R G Fin (κ.liftIn K s Rr Rv) s evs →
      ILiftsR A Ψ Q₀ Q Pw hf R G Fin (κ.liftIn K s Rr Rv) s evs := by
  induction h with
  | nil s => intro κ K Rr Rv _ _ _ _ _ _ hI; exact hI
  | @own s t u evs hs _ ih =>
    intro κ K Rr Rv hidle hA hd ht _ hB hI
    obtain ⟨hC, hR, hW, hroots, hP⟩ := hB t evs rfl
    have hidle := hidle ⟨.own t, List.mem_cons_self, fun _ _ h => nomatch h⟩
    refine ⟨hidle, LiftStepOK.of_entry hC hR hW hroots hP, fun K₁ hk₁ hd₁ hl₁ ht₁ => ?_⟩
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht
    have hA₁ := hA.liftIn_next (K₂ := K₁) hnd
    have hI₁ := hI K₁ hk₁ hd₁ hl₁ ht₁
    have e : (κ.liftIn K s Rr Rv).liftIn K₁ t (tokNext s.raw t.raw (κ.liftIn K s Rr Rv).g.raw)
        (tokNext s.resv t.resv (κ.liftIn K s Rr Rv).g.resv) =
        κ.liftIn (K ++ K₁) t (tokNext s.raw t.raw Rr) (tokNext s.resv t.resv Rv) :=
      RunState.liftIn_liftIn _ _ _ _ _ _ _ _ _
    rw [e] at hd₁ ht₁ hA₁ hI₁ ⊢
    have hd₀ := hd.mono hQ₀
    obtain ⟨Kc, -, hC', hb⟩ := hs.callGlobal (G := G) (fun _ h => h)
      (StepLedgerOK.of_entryP hd₀ hC hR hroots) hC
    have hC₁ : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D t (K ++ K₁) :=
      { hC' with
        inv := hd₁.inv
        skips := UntrackedSkips.append (fun x hx => hC'.skips x (List.mem_append_left _ hx))
          (hk₁.untracked fun c o ho => (hC.objs c o ho).1) }
    have hkeep := fun {c o} (hc : s.view.heap c = some o) (h0 : o.1.rc = 0) =>
      hs.keep_persistent hC hc h0
    have hW₁ := hs.readsLaid hW hC hb
    refine ih (fun _ => hidle) hA₁ hd₁ ht₁ (fun _ => hW₁.raw_packable) (fun _ _ _ =>
      ⟨hC₁, CallReads.next hC (fun _ => Nat.le_refl _) hR hb (hs.keeps hC), hW₁,
        fun g hg => (hroots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ => ⟨hkeep ho h0, hD⟩,
        (fun x hx hq o' ho' => by
          rcases hb.1 x hx with hx' | hn
          · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd₀.present x hq)
            obtain ⟨o'', ho'', h0⟩ := hkeep ho (hP x hx' hq o ho)
            rw [ho'] at ho''; cases ho''; exact h0
          · have := hd₀.present x hq
            simp only [RunState.liftIn] at this; rw [hn] at this; cases this)⟩) hI₁
  | @env s u V rd evs _ ih =>
    intro κ K Rr Rv hidle hA hd ht hpk _ hI c p σ' hO hV hrd hd' hl' ht'
    have hO' := hR _ _ _ _ hO
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO'.mine_eq]; exact hA.mine, by rw [hO'.mineTok_eq]; exact hA.mineTok,
        fun b hb => (OtherStepP.tok_mem hO' ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (OtherStepP.tok_mem hO' ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    obtain ⟨hLA, hI'⟩ := hI c p σ' hO hV hrd hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ'.g.CallIdle := fun ⟨e, he, hne⟩ =>
      GState.callIdle_of_filter (by
        rw [hO'.callMarks]
        exact List.filter_eq_nil_iff.mpr fun r hr => by
          simp [hidle ⟨e, List.mem_cons_of_mem _ he, hne⟩ r hr])
    have hpk' : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ (s.withView V rd).raw, Packable b.1 :=
      fun ⟨t, ht⟩ => hpk ⟨t, List.mem_cons_of_mem _ ht⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := σ') (K := []) (Rr := σ'.g.raw) (Rv := σ'.g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t evs' he =>
        have hL := hLA t evs' he
        have hpk := hpk' ⟨t, by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this
  | @mark s u w reqs V rd evs _ _ _ _ _ _ ih =>
    intro κ K Rr Rv hidle hA _ _ hpk _ hI
    obtain ⟨hdom, hI⟩ := hI
    refine ⟨hidle ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩, hdom, fun τ hS hV hrd hd' hl' ht' => ?_⟩
    have hA' : τ.At (s.withView V rd) := MarkSegmentP.at (hS.toP hR) hA hV hrd
    obtain ⟨hLA, hI'⟩ := hI τ hS hV hrd hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → τ.g.CallIdle := fun _ => hS.2.1
    have hpk' : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ (s.withView V rd).raw, Packable b.1 :=
      fun ⟨t, ht⟩ => hpk ⟨t, List.mem_cons_of_mem _ ht⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := τ) (K := []) (Rr := τ.g.raw) (Rv := τ.g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t evs' he =>
        have hL := hLA t evs' he
        have hpk := hpk' ⟨t, by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this
  | @refSwap s t u k x evs hs _ ih =>
    intro κ K Rr Rv hidle₀ hA hd _ hpk _ hI
    obtain ⟨hnQ, hroots, hdom, hk⟩ := hI
    have hidle : (κ.liftIn K s Rr Rv).g.CallIdle :=
      hidle₀ ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩
    -- the exchanged ref is read, so reached by the call and off the deletion list
    have hrx : s.Reads G x := by obtain ⟨_, _, _, _, _, hx, -⟩ := hs; exact hx
    obtain ⟨hreach, hnD⟩ := hrx.callAccessible_of_disciplineP hd (by rw [hA.view]) (fun q hq =>
      hq.elim (fun h => .inl (by rw [hA.mine]; omega)) fun h' =>
        (hroots q h').imp (fun h => by omega) fun h => by rw [hA.view]; exact h)
    refine ⟨hidle, hnQ, hnD, hd.noStale hreach.visible, hreach, by rw [hA.mine]; exact hdom,
      fun hd' hl' ht' => ?_⟩
    obtain ⟨e1, e2⟩ := hs.lists
    have hA' := hA.liftIn_same e1 e2
    obtain ⟨hLA, hI'⟩ := hk hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) →
        ((κ.liftIn K s Rr Rv).liftIn [] t (κ.liftIn K s Rr Rv).g.raw (κ.liftIn K s Rr Rv).g.resv).g.CallIdle :=
      fun _ => hidle
    have hpk' : (∃ t', CallEvent.own t' ∈ evs) → ∀ b ∈ t.raw, Packable b.1 :=
      fun ⟨t', ht'⟩ => by rw [e1]; exact hpk ⟨t', List.mem_cons_of_mem _ ht'⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := (κ.liftIn K s Rr Rv).liftIn [] t (κ.liftIn K s Rr Rv).g.raw (κ.liftIn K s Rr Rv).g.resv)
      (K := []) (Rr := ((κ.liftIn K s Rr Rv).liftIn [] t (κ.liftIn K s Rr Rv).g.raw
        (κ.liftIn K s Rr Rv).g.resv).g.raw)
      (Rv := ((κ.liftIn K s Rr Rv).liftIn [] t (κ.liftIn K s Rr Rv).g.raw
        (κ.liftIn K s Rr Rv).g.resv).g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t' evs' he =>
        have hL := hLA t' evs' he
        have hpk := hpk' ⟨t', by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this

theorem IRun.iLiftsR {Pw : Nat → Prop} (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ') (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) {σ : RunState} (ha : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle)
    (hL : ∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ s)
    (hpk : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1)
    (hI : IRestartsR A Ψ Q₀ Q Pw hf R G Fin σ s evs) :
    ILiftsR A Ψ Q₀ Q Pw hf R G Fin σ s evs := by
  have e := ha.eq_liftIn fun q => by have := hd.held_ge q; omega
  have := h.iLiftsR_in hR (Ψ := Ψ) (Fin := Fin) hQ₀ (κ := σ) (K := []) (Rr := σ.g.raw) (Rv := σ.g.resv) hidle
    (by rw [e]; exact ha) (by rw [e]; exact hd) (by rw [e]; exact ht) hpk (fun t evs' he =>
      have hL := hL t evs' he
      have hpk := hpk ⟨t, by rw [he]; exact List.mem_cons_self⟩
      ⟨CallGlobal.of_atP hd hl ht ha hL.ranges, hL.reads, hL.readsLaidP hd hl ha hpk, hL.roots, hL.protect⟩)
    (by rw [e]; exact hI)
  rwa [e] at this

end Lift

/-! ## The seed is carried by every step keeping backing -/

section Backed

variable {Q P : Nat → Prop} {hf c p : Nat → Nat}

/-- **Every object after was before, its backing carried**: each object
of `V'` is at its address in `V`, and allocator-backed in `V'` when it is
in `V`. A count change (`RcUpdate`, `IncEach`, a stale test's
adjustment) and a drop, which frees only what it deletes and keeps the
survivors' blocks, are such moves. -/
def AllocView.BackFwd (V V' : AllocView) : Prop :=
  ∀ x o', V'.heap x = some o' → ∃ o, V.heap x = some o ∧ (AllocBacked V x o → AllocBacked V' x o')

theorem AllocView.BackFwd.refl (V : AllocView) : V.BackFwd V :=
  fun _ o' h => ⟨o', h, id⟩

theorem AllocView.BackFwd.trans {V₁ V₂ V₃ : AllocView} (h₁ : V₁.BackFwd V₂) (h₂ : V₂.BackFwd V₃) :
    V₁.BackFwd V₃ := fun x o₃ h₃ => by
  obtain ⟨o₂, h₂', hb₂⟩ := h₂ x o₃ h₃
  obtain ⟨o₁, h₁', hb₁⟩ := h₁ x o₂ h₂'
  exact ⟨o₁, h₁', hb₂ ∘ hb₁⟩

/-- Each count rewritten by `g`, the blocks kept. -/
theorem AllocView.BackFwd.mapRc (V : AllocView) (g : Nat → Obj → Int) :
    V.BackFwd { V with heap := fun c => (V.heap c).map fun o => ({ o.1 with rc := g c o }, o.2) } :=
  fun x o' h => by
    cases hx : V.heap x with
    | none => simp [hx] at h
    | some o =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨o, rfl, fun hb => AllocBacked.transfer hb rfl (Obj.extent_withRc o _) fun _ hn => hn⟩

theorem AllocView.BackFwd.setRc (V : AllocView) (a : Nat) (v : Int) :
    V.BackFwd { V with heap := V.heap.setRc a v } := fun x o' h => by
  simp only [LeanHeap.setRc] at h
  split at h
  · next e =>
    subst e
    cases hx : V.heap x with
    | none => simp [hx] at h
    | some o =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨o, rfl, fun hb => AllocBacked.transfer hb rfl (Obj.extent_withRc o _) fun _ hn => hn⟩
  · exact ⟨o', h, fun hb => AllocBacked.transfer hb rfl rfl fun _ hn => hn⟩

theorem RcUpdate.backFwd {f : Int → Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : RcUpdate f a V rd V' rd') : V.BackFwd V' := by
  obtain ⟨o, -, rfl, -, -⟩ := h
  exact AllocView.BackFwd.setRc V a _

theorem IncEach.backFwd {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : IncEach ws V rd V' rd') : V.BackFwd V' := by
  obtain ⟨rfl, -, -⟩ := h
  exact AllocView.BackFwd.mapRc V fun c o => incIter o.1.rc (ws.count c)

theorem AllocView.BackFwd.freeObj (V : AllocView) (a : Nat) : V.BackFwd (V.freeObj a) :=
  fun x o' h => by
    simp only [AllocView.freeObj, LeanHeap.erase] at h
    split at h
    · cases h
    · next hxa =>
      refine ⟨o', h, fun hb => AllocBacked.transfer hb rfl rfl fun n hn => ?_⟩
      exact List.mem_filter.mpr ⟨hn, by simpa using hxa⟩

/-- A drop keeps the survivors' blocks: a count write keeps every block,
a deletion drops only its freed objects'. -/
theorem DropBy.backFwd {f : Int → Option Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DropBy f a V rd (.ok (V', rd'))) : V.BackFwd V' := by
  obtain ⟨o, -, hm⟩ := h
  split at hm
  · split at hm
    · obtain ⟨rfl, -⟩ := hm; exact AllocView.BackFwd.refl _
    · exact RcUpdate.backFwd hm
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    intro x o' hx'
    have hxF : x ∉ F := fun hm => by have := hD.freed x hm; simp at hx'; rw [this] at hx'; cases hx'
    cases hx : V.heap x with
    | none => have := hD.absent x hx; simp at hx'; rw [this] at hx'; cases hx'
    | some o₀ =>
      obtain ⟨rc', -, e⟩ := hD.survivors x o₀ hx hxF
      simp only at hx'; rw [e] at hx'; cases hx'
      exact ⟨o₀, rfl, fun hb => AllocBacked.transfer hb rfl (Obj.extent_withRc o₀ rc')
        fun n hn => List.mem_filter.mpr ⟨hn, by simpa using hxF⟩⟩

/-- A copy published at a fresh block `r` and then carried: every object
of the end absent at the start is backed. -/
theorem AllocView.BackFwd.addObj_fresh {V V' : AllocView} {r x : Nat} {o o' : Obj}
    (h : (V.addObj r o).BackFwd V') (hx : V.heap x = none) (hx' : V'.heap x = some o') :
    AllocBacked V' x o' := by
  obtain ⟨o₁, h₁, hb⟩ := h x o' hx'
  simp only [AllocView.addObj, LeanHeap.set] at h₁
  split at h₁
  · next e =>
    subst e; cases h₁
    exact hb (AllocBacked.of_extent (by simp [AllocView.addObj]))
  · rw [hx] at h₁; cases h₁

theorem CopySarray.fresh_backed {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : CopySarray E a cap V rd (.ok (r, V', rd'))) {x : Nat} {o' : Obj}
    (hx : V.heap x = none) (hx' : V'.heap x = some o') : AllocBacked V' x o' := by
  obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := h
  exact (DropBy.backFwd hd).addObj_fresh hx hx'

theorem CopyString.fresh_backed {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : CopyString E a cap V rd (.ok (r, V', rd'))) {x : Nat} {o' : Obj}
    (hx : V.heap x = none) (hx' : V'.heap x = some o') : AllocBacked V' x o' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
  exact (DropBy.backFwd hd).addObj_fresh hx hx'

theorem CopyExpandArray.fresh_backed {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
    {V V' : AllocView} {rd rd' : ByteReader} (h : CopyExpandArray E a expand V rd (.ok (r, V', rd')))
    {x : Nat} {o' : Obj} (hx : V.heap x = none) (hx' : V'.heap x = some o') : AllocBacked V' x o' := by
  obtain ⟨_, _, _, _, _, _, _, _, hrest⟩ := h
  split at hrest
  · obtain ⟨rfl, -⟩ := hrest
    exact (AllocView.BackFwd.freeObj _ a).addObj_fresh hx hx'
  · obtain ⟨_, _, hinc, hdec⟩ := hrest
    exact (hinc.backFwd.trans (DropBy.backFwd hdec)).addObj_fresh hx hx'

/-- **A primitive's new objects are allocator-backed**: only a copy makes
one, published at its fresh block (`AllocView.addObj`), which the drop
after it keeps. -/
theorem Prim.fresh_backed {s : GState} {V' : AllocView} {rd' : ByteReader} {L' : List InFlight}
    (h : Prim A c p s V' rd' L') {x : Nat} {o' : Obj} (hx : s.V.heap x = none)
    (hx' : V'.heap x = some o') : AllocBacked V' x o' := by
  have nf : ∀ {H : LeanHeap}, RCMove s.V.heap H (fun _ => False) → H = V'.heap →
      AllocBacked V' x o' := fun hm e => by
    have := hm.1 x hx id; rw [e, hx'] at this; cases this
  cases h with
  | scratch => rw [hx] at hx'; cases hx'
  | incRefN _ _ _ _ _ _ hi => exact nf hi.rcMove rfl
  | decRefLive _ _ _ _ hd => exact nf hd.rcMove rfl
  | decRef _ hd _ _ => exact nf hd.rcMove rfl
  | decRefCold _ _ hd _ _ => exact nf hd.rcMove rfl
  | freeObject hp _ hf => exact nf (hf.rcMove hp.1.not_persistent) rfl
  | miFree hp _ hf => exact nf (hf.rcMove hp) rfl
  | copySarray _ _ hc _ _ => exact hc.fresh_backed hx hx'
  | copyString _ _ hc _ _ => exact hc.fresh_backed hx hx'
  | copyArray _ _ _ hc _ _ _ => exact hc.fresh_backed hx hx'
  | sarrayEnsure _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; rw [hx] at hx'; cases hx'
    · exact hm.fresh_backed hx hx'
  | stringEnsure _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; rw [hx] at hx'; cases hx'
    · exact hm.fresh_backed hx hx'
  | arrayEnsure _ _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; rw [hx] at hx'; cases hx'
    · exact hm.fresh_backed hx hx'

theorem IncAdjusts.backFwd {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {ρ : Type} [DecidableEq ρ] {rec : Nat → Nat → ρ} {P₀ : List ρ} {V V' : AllocView}
    {rd rd' : ByteReader} {L L' : List InFlight} {P P' : List ρ}
    (h : IncAdjusts A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') : V.BackFwd V' := by
  induction h with
  | refl => exact AllocView.BackFwd.refl _
  | tail _ h₁ ih =>
    obtain ⟨c, o, d, -, -, -, e, -⟩ := h₁.view
    rw [e]; exact ih.trans (AllocView.BackFwd.setRc _ c _)

/-- **No step but `assumed`, an allocation's adoption and a primitive's
copy makes an object, and each of those it makes at a nonzero count is
allocator-backed**: an adoption publishes its block of the object's
extent (`AllocView.publish`), a copy its fresh block (`Prim.fresh_backed`),
and `assumed`'s new objects are at count 0. -/
theorem EnvStepP.fresh_backed {g g' : GState} (h : EnvStepP A Ψ Q P hf c p g g') {x : Nat} {o' : Obj}
    (hx : g.V.heap x = none) (hx' : g'.V.heap x = some o') (hrc : o'.1.rc ≠ 0) :
    AllocBacked g'.V x o' := by
  have none_of : g'.V.heap x = g.V.heap x → AllocBacked g'.V x o' := fun e => by
    rw [e, hx] at hx'; cases hx'
  have set_of : ∀ {y : Nat} {oy oy' : Obj}, g.V.heap y = some oy → g'.V.heap = g.V.heap.set y oy' →
      AllocBacked g'.V x o' := fun hy e => none_of (by
    rw [e]; simp only [LeanHeap.set]; split
    · next e' => subst e'; rw [hx] at hy; cases hy
    · rfl)
  have del_of : ∀ {c : Nat → Nat}, DelStep A c g g' → AllocBacked g'.V x o' := fun hdl => by
    rcases hdl.heap x with e | ⟨_, _, h₁, -, -⟩ | e
    · exact none_of e
    · rw [hx] at h₁; cases h₁
    · rw [hx'] at e; cases e
  have fwd_of : g.V.BackFwd g'.V → AllocBacked g'.V x o' := fun hb => by
    obtain ⟨_, h₁, -⟩ := hb x o' hx'; rw [hx] at h₁; cases h₁
  cases h with
  | prim hp => exact hp.1.fresh_backed hx hx'
  | stale hp =>
    obtain ⟨g₁, hp, ha, -⟩ := hp
    obtain ⟨o₁, h₁, hb⟩ := ha.backFwd x o' hx'
    exact hb (hp.1.fresh_backed hx h₁)
  | mark hm =>
    refine none_of ?_
    rcases hm.heap with e | e <;> rw [e] <;> simp [LeanHeap.markRc, hx]
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ _ hnew => exact absurd (hnew x o' hx hx').1 hrc
  | write hy _ _ _ _ hV => exact set_of hy (by rw [hV])
  | del hdl => exact del_of hdl
  | alloc ha =>
    cases ha with
    | alloc _ _ _ hV => exact none_of (by rw [hV])
    | reserve _ _ hV => exact none_of (by rw [hV])
    | init _ _ _ _ hV => exact none_of (by rw [hV])
    | free _ _ hV => exact none_of (by rw [hV])
    | @retire _ _ a o _ _ _ _ _ _ hV =>
      refine none_of ?_
      rw [hV]; simp only [AllocView.retire, LeanHeap.erase]; split
      · next e => subst e; rw [hx]
      · rfl
    | @adopt _ _ a o _ _ ha _ _ _ hV =>
      rw [hV] at hx' ⊢
      simp only [AllocView.publish] at hx'
      split at hx'
      · next e =>
        subst e; cases hx'
        exact AllocBacked.of_extent (by simp [AllocView.publish])
      · rw [hx] at hx'; cases hx'
  | slot hy _ _ _ _ _ hV => exact set_of hy (by rw [hV])
  | walk hw =>
    obtain ⟨N, hW⟩ := hw.writes
    refine none_of ?_
    rw [hW.2.2.1.1]; simp [LeanHeap.markRc, hx]
  | @update _ _ _ _ y oy oy' hu _ =>
    by_cases e : x = y
    · rw [e, hu.obj] at hx; cases hx
    · exact none_of (hu.heap_ne e)
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ _ hdom =>
      have := hdom x; simp [hx, hx'] at this
    | spendDel _ _ _ hdl => exact del_of hdl
    | release _ _ _ _ e => exact none_of (by rw [e])
    | erase _ _ _ _ _ e => exact none_of (by rw [e])
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => exact none_of (by rw [e])
    | spendAbort _ _ _ _ e => exact none_of (by rw [e])
    | spendCommit _ _ _ _ _ _ _ _ _ _ _ hup => exact fwd_of hup.backFwd
  | pending hp _ =>
    rcases hp.rcMove_or with hm | ⟨w, hd, cap, xs, -, hw, -, he⟩ | ⟨y, hd, size, v, v', hy, -, -, he, -⟩ |
        ⟨t, a, o, -, ha, -, -, -, he, -⟩
    · have := hm.1 x hx id; rw [hx'] at this; cases this
    · by_cases e : x = w.dst
      · rw [e, hw] at hx; cases hx
      · exact none_of (he x e)
    · by_cases e : x = y
      · rw [e, hy] at hx; cases hx
      · exact none_of (he x e)
    · by_cases e : x = a
      · rw [e, ha] at hx; cases hx
      · exact none_of (he x e)

/-- **A persistent survivor stays persistent**: an object at count 0
before a step and allocated after is at count 0 after
(`EnvStepP.persistent_fwd`'s arms, without its deletion-list premises:
an object a step frees is no survivor). -/
theorem EnvStepP.zero_keep {g g' : GState} (h : EnvStepP A Ψ Q P hf c p g g') {r : Nat} {o o' : Obj}
    (ho : g.V.heap r = some o) (h0 : o.1.rc = 0) (ho' : g'.V.heap r = some o') : o'.1.rc = 0 := by
  suffices ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 by
    obtain ⟨o'', h1, h2⟩ := this; rw [ho'] at h1; cases h1; exact h2
  have hsame : g'.V.heap r = g.V.heap r → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
    fun e => ⟨o, by rw [e, ho], h0⟩
  have hdel : ∀ {c : Nat → Nat}, DelStep A c g g' → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
    fun hdl => by
      rcases hdl.heap r with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
      · exact hsame e
      · rw [ho] at h₁; cases h₁
        rw [h0] at hdec
        exact ⟨_, h₂, hdec.zero⟩
      · rw [ho'] at e; cases e
  have hun : ∀ {o₁ : Obj}, g.V.heap r = some o₁ → isUnshared o₁.1.rc = true → False :=
    fun h1 hu => by
      rw [ho] at h1; cases h1; rw [h0] at hu; exact absurd hu (by decide)
  cases h with
  | prim hp => obtain ⟨_, hmv⟩ := hp.1.rcMove; exact hsame (hmv.2.1 r o ho h0)
  | stale hp => obtain ⟨_, hmv⟩ := hp.rcMove; exact hsame (hmv.2.1 r o ho h0)
  | mark hm' => exact ⟨o, hm'.persistent_fwd ho h0, h0⟩
  | assumed _ _ _ _ _ _ _ _ _ hlive _ _ hrc =>
    obtain ⟨o', ho'⟩ := hlive r o ho
    exact ⟨o', ho', by rw [hrc r o o' ho ho']; exact h0⟩
  | @write _ _ _ _ x ox b hx _ _ _ _ hV =>
    rw [hV]
    by_cases e : r = x
    · subst e; rw [ho] at hx; cases hx
      exact ⟨(o.1, b), by simp [LeanHeap.set], h0⟩
    · exact ⟨o, by simp [LeanHeap.set, e, ho], h0⟩
  | del hdl => exact hdel hdl
  | alloc ha =>
    rcases ha.heap r with e | ⟨e, -⟩ | ⟨o₁, ho₁, -, hrc, -⟩
    · exact hsame e
    · rw [ho] at e; cases e
    · rw [ho] at ho₁; cases ho₁; omega
  | @slot _ _ _ _ y oy oy' hy _ _ _ _ hg hV =>
    by_cases e : r = y
    · subst e; exact (hun hy hg.unshared).elim
    · exact hsame (by rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h e)
  | walk hw => exact ⟨o, hw.persistent_fwd ho h0, h0⟩
  | @update _ _ _ _ y oy oy' hu _ =>
    by_cases e : r = y
    · subst e; exact (hun hu.obj hu.guard.unshared).elim
    · exact hsame (hu.heap_ne e)
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ hp => obtain ⟨_, hmv⟩ := hp.1.rcMove; exact hsame (hmv.2.1 r o ho h0)
    | spendDel _ _ _ hdl => exact hdel hdl
    | release _ _ _ _ e => exact hsame (by rw [e])
    | erase _ _ _ _ _ e => exact hsame (by rw [e])
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => exact hsame (by rw [e])
    | spendAbort _ _ _ _ e => exact hsame (by rw [e])
    | @spendCommit _ _ _ b _ _ ob _ _ _ _ _ _ hob _ hrc _ _ hup =>
      refine hsame ?_
      rw [hup.heap_apply hob]
      by_cases e : r = b
      · subst e; rw [hob] at ho; cases ho; omega
      · simp only [e, ↓reduceIte]
  | pending hp _ => exact hp.persistent_fwd ho h0

/-- **A step keeping backing carries the seed** (ASSUMED-BACKING): after
an `OtherStepPB` step from a heap whose nonzero-count objects are
allocator-backed, so is the heap after it. A survivor at a nonzero count
after was at one before (`EnvStepP.zero_keep`), so backed, and stays
backed (`OtherStepPB.backed`); a new object at a nonzero count is backed
(`EnvStepP.fresh_backed`). -/
theorem OtherStepPB.heapBacked {σ σ' : RunState} (h : OtherStepPB A Ψ Q P hf c p σ σ')
    (hB : HeapBacked σ) : HeapBacked σ' := by
  intro x o' hx' hrc
  cases hx : σ.g.V.heap x with
  | none => exact h.step.fresh_backed hx hx' hrc
  | some o =>
    have h0 : o.1.rc ≠ 0 := fun h0 => hrc (h.step.zero_keep hx h0 hx')
    exact h.backed x o o' hx hx' (hB x o hx h0)

/-! ## Every step but `assumed` keeps backing

`GState.BackingKept`'s and `OtherStepPB`'s docstrings say that, of the
other threads' steps, only an `assumed` one can break backing. This is
that claim: every `EnvStepP` step keeps backing or is a private,
exclusive rewrite keeping the allocator records
(`EnvStepP.backingKept_or_assumed`), proved per relation below. -/

/-- **Backing kept across two views**: every object at its address in
both, allocator-backed in the first, is allocator-backed in the second
(`GState.BackingKept` at the views; not trusted: a proof device). -/
def AllocView.BackKeep (V V' : AllocView) : Prop :=
  ∀ x o o', V.heap x = some o → V'.heap x = some o' → AllocBacked V x o → AllocBacked V' x o'

theorem AllocView.BackKeep.refl (V : AllocView) : V.BackKeep V := fun _ _ _ h h' hb => by
  rw [h] at h'; cases h'; exact hb

theorem AllocView.BackFwd.backKeep {V V' : AllocView} (h : V.BackFwd V') : V.BackKeep V' :=
  fun x o o' ho ho' hb => by
    obtain ⟨o₁, h₁, hb₁⟩ := h x o' ho'
    rw [ho] at h₁; cases h₁; exact hb₁ hb

theorem AllocView.BackKeep.trans_fwd {V₁ V₂ V₃ : AllocView} (h₁ : V₁.BackKeep V₂)
    (h₂ : V₂.BackFwd V₃) : V₁.BackKeep V₃ := fun x o o₃ ho ho₃ hb => by
  obtain ⟨o₂, h₂', hb₂⟩ := h₂ x o₃ ho₃
  exact hb₂ (h₁ x o o₂ ho h₂' hb)

/-- An object keeping its extent and backing class, and every block at
its address, stays allocator-backed. -/
theorem AllocBacked.keep {V V' : AllocView} {c : Nat} {o o' : Obj} (h : AllocBacked V c o)
    (he : o'.extent = o.extent) (hs : o'.2.someBlock = o.2.someBlock)
    (hkeep : ∀ n, (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks) : AllocBacked V' c o' := by
  rw [allocBacked_iff] at h ⊢
  rw [he, hs]
  split
  · next hc => simp only [hc, ↓reduceIte] at h; obtain ⟨n, hn⟩ := h; exact ⟨n, hkeep n hn⟩
  · next hc => simp only [hc, ↓reduceIte, Bool.false_eq_true] at h; exact hkeep _ h

/-- A copy's block added (`AllocView.addObj`) keeps backing: the
survivors keep their blocks, and an object it replaces is backed by the
block it adds. -/
theorem AllocView.BackKeep.addObj (V : AllocView) (r : Nat) (o : Obj) : V.BackKeep (V.addObj r o) :=
  fun x o₁ o₂ ho ho' hb => by
    simp only [AllocView.addObj, LeanHeap.set] at ho'
    split at ho'
    · next e => subst e; cases ho'; exact AllocBacked.of_extent (by simp [AllocView.addObj])
    · rw [ho] at ho'; cases ho'
      exact AllocBacked.transfer hb rfl rfl fun n hn => List.mem_cons_of_mem _ hn

/-- A publication (`AllocView.publish`) keeps backing, as `addObj`. -/
theorem AllocView.BackKeep.publish (V : AllocView) (p : Nat) (o : Obj) : V.BackKeep (V.publish p o) :=
  fun x o₁ o₂ ho ho' hb => by
    simp only [AllocView.publish] at ho'
    split at ho'
    · next e => subst e; cases ho'; exact AllocBacked.of_extent (by simp [AllocView.publish])
    · rw [ho] at ho'; cases ho'
      exact AllocBacked.transfer hb rfl rfl fun n hn => List.mem_cons_of_mem _ hn

/-- One object replaced by one of the same extent and backing class,
the blocks kept, keeps backing. -/
theorem AllocView.BackKeep.set (V : AllocView) {y : Nat} {o o' : Obj} (hy : V.heap y = some o)
    (he : o'.extent = o.extent) (hs : o'.2.someBlock = o.2.someBlock) :
    V.BackKeep { V with heap := V.heap.set y o' } := fun x o₁ o₂ ho ho' hb => by
  simp only [LeanHeap.set] at ho'
  split at ho'
  · next e => subst e; cases ho'; rw [hy] at ho; cases ho; exact hb.keep he hs fun _ hn => hn
  · rw [ho] at ho'; cases ho'; exact hb.keep rfl rfl fun _ hn => hn

/-- A retirement (`AllocView.retire`) frees only the retired object's
blocks. -/
theorem AllocView.BackFwd.retire (V : AllocView) (a n : Nat) : V.BackFwd (V.retire a n) :=
  fun x o' h => by
    simp only [AllocView.retire, LeanHeap.erase] at h
    split at h
    · cases h
    · next hxa =>
      refine ⟨o', h, fun hb => AllocBacked.transfer hb rfl rfl fun n hn => ?_⟩
      exact List.mem_filter.mpr ⟨hn, by simpa using hxa⟩

/-- A count rewrite of a marking (`LeanHeap.markRc`) keeps backing. -/
theorem AllocView.BackFwd.markRc (V : AllocView) (M : List Nat) (f : Int → Int) :
    V.BackFwd { V with heap := V.heap.markRc M f } := fun x o' h => by
  obtain ⟨o, ho, hb, -, hot, -, -⟩ := LeanHeap.markRc_some h
  refine ⟨o, ho, fun hk => AllocBacked.transfer hk hb ?_ fun _ hn => hn⟩
  obtain ⟨⟨rc', cs', ot', tg'⟩, b'⟩ := o'
  obtain ⟨⟨rc, cs, ot, tg⟩, b⟩ := o
  simp only at hb hot; subst hb hot
  cases b' <;> rfl

theorem MarkWrites.backFwd {M : List Nat} {f : Int → Int} {V V' : AllocView} {rd rd' : ByteReader}
    (h : MarkWrites M f V rd V' rd') : V.BackFwd V' := by
  obtain ⟨rfl, -⟩ := h; exact AllocView.BackFwd.markRc V M f

theorem EnvMark.backFwd {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') : s.V.BackFwd V' := by
  cases h with
  | markMt _ _ _ _ _ hm => obtain ⟨_, _, hw⟩ := hm.ok; exact hw.backFwd
  | markPersistent _ _ _ _ hm => obtain ⟨_, _, hw⟩ := hm.ok; exact hw.backFwd

theorem FreeObject.backFwd {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : FreeObject a V rd (.ok (V', rd'))) : V.BackFwd V' := by
  obtain ⟨o, n, -, -, rfl, -⟩ := h; exact AllocView.BackFwd.freeObj V a

theorem MiFree.backFwd {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : MiFree a V rd (.ok (V', rd'))) : V.BackFwd V' := by
  rcases h with ⟨n, -, rfl, -⟩ | h
  · exact fun _ o' h => ⟨o', h, id⟩
  · exact h.backFwd

theorem CopySarray.backKeep {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : CopySarray E a cap V rd (.ok (r, V', rd'))) : V.BackKeep V' := by
  obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := h
  exact (AllocView.BackKeep.addObj _ _ _).trans_fwd (DropBy.backFwd hd)

theorem CopyString.backKeep {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : CopyString E a cap V rd (.ok (r, V', rd'))) : V.BackKeep V' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
  exact (AllocView.BackKeep.addObj _ _ _).trans_fwd (DropBy.backFwd hd)

theorem CopyExpandArray.backKeep {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
    {V V' : AllocView} {rd rd' : ByteReader} (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    V.BackKeep V' := by
  obtain ⟨_, _, _, _, _, _, _, _, hrest⟩ := h
  split at hrest
  · obtain ⟨rfl, -⟩ := hrest
    exact (AllocView.BackKeep.addObj _ _ _).trans_fwd (AllocView.BackFwd.freeObj _ a)
  · obtain ⟨_, _, hinc, hdec⟩ := hrest
    exact (AllocView.BackKeep.addObj _ _ _).trans_fwd (hinc.backFwd.trans (DropBy.backFwd hdec))

/-- **A primitive keeps backing**: a count write, a drop or a free keeps
the survivors' blocks, and a copy adds its own block. -/
theorem Prim.backKeep {s : GState} {V' : AllocView} {rd' : ByteReader} {L' : List InFlight}
    (h : Prim A c p s V' rd' L') : s.V.BackKeep V' := by
  cases h with
  | scratch => exact AllocView.BackKeep.refl _
  | incRefN _ _ _ _ _ _ hi => unfold IncRefN at hi; exact (RcUpdate.backFwd hi).backKeep
  | decRefLive _ _ _ _ hd =>
    obtain ⟨_, _, -, -, hu⟩ := hd; exact hu.backFwd.backKeep
  | decRef _ hd _ _ => exact (DropBy.backFwd hd).backKeep
  | decRefCold _ _ hd _ _ => exact (DropBy.backFwd hd).backKeep
  | freeObject _ _ hf => exact hf.backFwd.backKeep
  | miFree _ _ hf => exact hf.backFwd.backKeep
  | copySarray _ _ hc _ _ => exact hc.backKeep
  | copyString _ _ hc _ _ => exact hc.backKeep
  | copyArray _ _ _ hc _ _ _ => exact hc.backKeep
  | sarrayEnsure _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; exact AllocView.BackKeep.refl _
    · exact hm.backKeep
  | stringEnsure _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; exact AllocView.BackKeep.refl _
    · exact hm.backKeep
  | arrayEnsure _ _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; exact AllocView.BackKeep.refl _
    · exact hm.backKeep

theorem GState.BackingKept.of_V_eq {g g' : GState} (h : g'.V = g.V) : g.BackingKept g' := by
  intro x o o' ho ho' hb; rw [h, ho] at ho'; cases ho'; rw [h]; exact hb

theorem GState.BackingKept.of_rcUpdate {g g' : GState} {f : Int → Int} {a : Nat} {rd rd' : ByteReader}
    (h : RcUpdate f a g.V rd g'.V rd') : g.BackingKept g' :=
  (RcUpdate.backFwd h).backKeep

theorem GState.BackingKept.of_set {g g' : GState} {y : Nat} {o o' : Obj}
    (hV : g'.V = { g.V with heap := g.V.heap.set y o' }) (hy : g.V.heap y = some o)
    (he : o'.extent = o.extent) (hs : o'.2.someBlock = o.2.someBlock) : g.BackingKept g' := by
  intro x o₁ o₂ ho ho' hb; rw [hV] at ho' ⊢; exact AllocView.BackKeep.set _ hy he hs x o₁ o₂ ho ho' hb

theorem GState.BackingKept.of_pending {g g' : GState} {P' : List (Nat × Nat)}
    (hV : g'.V = { g.V with pending := P' }) : g.BackingKept g' := by
  intro x o o' ho ho' hb; rw [hV] at ho' ⊢; rw [ho] at ho'; cases ho'; exact hb

/-- A slot write keeps the backing class: a ref's or a thunk's. -/
theorem SlotWrite.someBlock {b b' : ObjBody} (h : SlotWrite b b') : b'.someBlock = b.someBlock := by
  cases h <;> rfl

theorem SlotStore.someBlock {b b' : ObjBody} {u v : Nat} (h : SlotStore b u v b') :
    b'.someBlock = b.someBlock := by
  cases h <;> rfl

theorem SlotAct.someBlock {y : Nat} {o o' : Obj} {L L' : List InFlight} (h : SlotAct y o L o' L' c p) :
    o'.2.someBlock = o.2.someBlock := by
  cases h with
  | giveUp => rfl
  | store hs => exact hs.someBlock
  | copy _ hs => exact hs.someBlock
  | layout he => simp only [he]; rfl

/-- An update in place keeps the backing class: its kind is kept
(`InPlace` relates bodies of one kind). -/
theorem UpdateAct.someBlock {o o' : Obj} (h : UpdateAct o o' c p) : o'.2.someBlock = o.2.someBlock := by
  cases h with
  | push he => simp only [he]; rfl
  | store hs => exact hs.someBlock
  | layout he => simp only [he]; rfl
  | sarray he => simp only [he]; rfl
  | string he => simp only [he]; rfl
  | rewrite hip =>
    obtain ⟨-, hk⟩ := hip
    revert hk
    cases o.2 <;> cases o'.2 <;> simp [ObjBody.someBlock]

theorem DelStep.backFwd {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') : s.V.BackFwd s'.V := by
  cases h
  all_goals first
    | (have hV : s'.V = s.V := by assumption
       rw [hV]; exact AllocView.BackFwd.refl _)
    | exact RcUpdate.backFwd (by assumption)
    | exact FreeObject.backFwd (by assumption)

theorem AllocStep.backingKept {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') :
    s.BackingKept s' := by
  cases h with
  | alloc _ _ _ hV => exact .of_pending hV
  | reserve _ _ hV => exact .of_pending hV
  | init _ _ _ _ hV => exact .of_V_eq hV
  | free _ _ hV => exact .of_pending hV
  | retire _ _ _ _ _ _ hV =>
    intro x o o' ho ho' hb; rw [hV] at ho' ⊢
    exact (AllocView.BackFwd.retire _ _ _).backKeep x o o' ho ho' hb
  | adopt _ _ _ _ _ _ hV =>
    intro x o o' ho ho' hb; rw [hV] at ho' ⊢
    exact AllocView.BackKeep.publish _ _ _ x o o' ho ho' hb

theorem PendStep.backingKept {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s') :
    s.BackingKept s' := by
  cases h with
  | resolve _ _ _ _ _ _ _ _ _ _ hi _ hadj =>
    unfold IncRefN at hi; exact ((RcUpdate.backFwd hi).trans hadj.backFwd).backKeep
  | @getInc _ _ _ w _ _ hsc hns =>
    by_cases e : IsScalar w
    · exact .of_V_eq (hsc e).1
    · obtain ⟨_, _, _, _, _, _, hi, _⟩ := hns e
      unfold IncRefN at hi; exact .of_rcUpdate hi
  | _ =>
    first
      | exact .of_V_eq (by assumption)
      | exact .of_rcUpdate (by assumption)
      | (refine .of_set (by assumption) (by assumption) ?_ ?_ <;> rfl)

theorem MarkCleanup.backingKept {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    s.BackingKept s' := by
  cases h with
  | spendLive _ _ _ hp => exact hp.1.backKeep
  | spendDel _ _ _ hdl => exact hdl.backFwd.backKeep
  | release _ _ _ _ e => subst e; exact GState.BackingKept.refl _
  | erase _ _ _ _ _ e => subst e; exact GState.BackingKept.refl _
  | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; exact GState.BackingKept.refl _
  | spendAbort _ _ _ _ e => subst e; exact GState.BackingKept.refl _
  | spendCommit _ _ _ _ _ _ _ _ _ _ _ hup => exact .of_rcUpdate hup

/-- **Every step of the other threads but `assumed` keeps backing**
(ASSUMED-BACKING; `GState.BackingKept`'s and `OtherStepPB`'s docstrings):
an `EnvStepP` step keeps backing, or it changes only objects that were
absent or that a thread held exclusively, keeping the allocator records
(the `assumed` rewrite, which may move an object to another extent inside
its recorded block). Each relation's proof is above: a primitive's
(`Prim.backKeep`), a stale test's adjustment (`IncAdjusts.backFwd`), a
marking's (`EnvMark.backFwd`, `MarkWrites.backFwd`), a deletion's
(`DelStep.backFwd`), an allocator step's (`AllocStep.backingKept`), a
slot write's, slot action's and update's (the extent and backing class
kept: `SlotWrite.extent`, `SlotAct.extent`, `UpdateAct.extent` and their
`someBlock`), a pending operation's (`PendStep.backingKept`) and a mark
cleanup's (`MarkCleanup.backingKept`). -/
theorem EnvStepP.backingKept_or_assumed {g g' : GState} (h : EnvStepP A Ψ Q P hf c p g g') :
    g.BackingKept g' ∨
      g'.V.blocks = g.V.blocks ∧ ∃ own : Nat → Nat, (∀ q, own q ≤ g.held q) ∧
        ∀ x, g'.V.heap x ≠ g.V.heap x → g.V.heap x = none ∨ GlobalExclusive g.V.heap g.held own g.L x := by
  cases h with
  | prim hp => exact .inl hp.1.backKeep
  | stale hp =>
    obtain ⟨g₁, hp, ha, -⟩ := hp
    exact .inl (hp.1.backKeep.trans_fwd ha.backFwd)
  | mark hm => exact .inl hm.backFwd.backKeep
  | @assumed _ _ own _ _ hown hx _ _ _ _ _ _ _ _ hb => exact .inr ⟨hb, own, hown, hx⟩
  | @write _ _ _ _ x o b hx hw _ _ _ hV =>
    exact .inl (.of_set hV hx (SlotWrite.extent hw) hw.someBlock)
  | del hdl => exact .inl hdl.backFwd.backKeep
  | alloc ha => exact .inl ha.backingKept
  | @slot _ _ _ _ y o o' hy ha _ _ _ _ hV => exact .inl (.of_set hV hy ha.extent ha.someBlock)
  | walk hw =>
    obtain ⟨N, hW⟩ := hw.writes
    exact .inl hW.2.2.1.backFwd.backKeep
  | update hu _ => exact .inl (.of_set hu.view hu.obj hu.act.extent hu.act.someBlock)
  | cleanup hc => exact .inl hc.backingKept
  | pending hp _ => exact .inl hp.backingKept

end Backed

end LeanObjectModel
