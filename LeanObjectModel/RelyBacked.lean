/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallLiftI

/-!
# The other threads' steps keeping allocator backing (ASSUMED-BACKING)

`EnvStepP.assumed` (RelySteps.lean) admits a private, exclusive rewrite of
an object that changes its extent inside the block the allocator recorded
for it: a count-1 string at capacity 8 (extent 40, block `(x, 40)`)
rewritten to capacity 1 (extent 33) is an `OtherStepP` step
(tests/LeanObjectModelTests/RelyBacked.lean, `assumed_shrink_not_pb`), after
which the object is not `AllocBacked`. The runtime makes no such rewrite:
an object's `m_capacity` is written only when it is allocated, and its byte
size is computed from the capacity (below). This file states the variant of
the other threads' step that keeps allocator backing (`OtherStepPB`,
trusted), and the lift chain of CallLiftI.lean written once over an
arbitrary rely step `R` (`MarkSegmentR`, `MarkFailSegmentR`, `ILiftsR`,
`IEnvStepsR`, `ILiftTraceR`, `IRestartsR`, trusted: each the merged
definition with `R` for `OtherStepP A Ψ Q P hf`, checked to be a copy by
scripts/check_copies.py). The merged definitions are unchanged.

Untrusted, proved here:
- `HeapBacked σ`, every object at a nonzero count allocator-backed, carried
  by every `OtherStepPB` step (`OtherStepPB.heapBacked`);
- the chain at `R = OtherStepP A Ψ Q P hf` is the merged one
  (`iLiftsR_otherStepP` and its siblings);
- the merged lift theorems at any `R` implying `OtherStepP`
  (`IRun.iLiftsR`, `ILiftsR.fin`, `ILiftsR.trace`, `ILiftsR.traceIdle`,
  `ILiftsR.run`).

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
inside the recorded block); an in-place update keeps the backing class
and the extent (`InPlace`, `UpdateAct.rewrite`). -/
def GState.BackingKept (g g' : GState) : Prop :=
  ∀ x o o', g.V.heap x = some o → g'.V.heap x = some o' → AllocBacked g.V x o →
    AllocBacked g'.V x o'

/-- **The other threads' step keeping allocator backing** (trusted,
docs/TRUST.md; ASSUMED-BACKING): an `OtherStepP` step after which every
object live before and after it and allocator-backed before is
allocator-backed after (`GState.BackingKept`). It excludes only the
`assumed` rewrites the runtime does not make (`GState.BackingKept`'s
evidence). -/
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
asked only after a step that keeps allocator backing, so a client may
carry `HeapBacked` along the run (`OtherStepPB.heapBacked`). -/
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

/-! ## Not trusted: the chain's structure, its instance at `OtherStepP`

Below, nothing is trusted (docs/TRUST.md, *Not trusted*). -/

/-- **A heap backed by its allocator records**: every object at a
nonzero count is allocator-backed (`AllocBacked`). The seed a client
asks at a run's entry (this file's module docstring gives the runtime
justification and what it excludes); carried by every `OtherStepPB`
step (`OtherStepPB.heapBacked`). -/
def HeapBacked (σ : RunState) : Prop :=
  ∀ c o, σ.g.V.heap c = some o → o.1.rc ≠ 0 → AllocBacked σ.g.V c o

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
each of whose steps is an `OtherStepP` one (`hR`): the same proofs, the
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

theorem ILiftsR.traceIdle {Pw : Nat → Prop} (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ') (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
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
        ILiftsR.traceIdle hR hQ₀ hM hrest (hk K₂ hS hd₁ hl₁ ht₁) (hA.liftIn_next hnd) hd₁ hl₁ ht₁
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

end LeanObjectModel
