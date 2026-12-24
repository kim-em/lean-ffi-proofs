/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.SeqR

/-!
# A labelled temporary run over the sequencing spine (OPSPLIT 3, OP3-5-TEMP)

`TempRunS` (`LeanObjectModel/TempRunS.lean`) labels a big-number call's
temporary references to an argument `a` along a run whose own steps
attribute the call no writer (`cw = ⊥`) and whose drops are whole. This
module restates that labelling as one edge judgement composed with the
sequencing spine `GRunS.SeqOn` (`LeanObjectModel/SeqOn.lean`), so that
one labelled run serves both of the spine's instances: the trivial phase
(`GRunS.Seq`, whose own steps may run writers of the call's) and the
release phase (`SeqR`, the call's split drops, OP3-5-REL).

- `TempPh`, **the temporary accounting carried along the run**: the open
  temporaries the call holds directly (`n`), its ordinary holders (`S`),
  whether a direct temporary retain's passed test is open (`inc`), and a
  writer component (`wr`), whose type is the writer label family's.
- `liveWriters`, `WriterEdge`: the call's live writer records at an
  index, and **whether an own edge is a writer edge of the call's**: its
  live writer records differ (the old index before, the successor index
  after), or it opens an increment check while a writer of the call's is
  live.
- `AtomicTempLabel`, **`TempRunS`'s eight labelled arms as one-edge
  labels**: their premises and updates as in `TempRunS`, the own witness
  `GRunS.seqOwn`'s at the live index, the writer component kept.
- `TempLabel`, **the temporary label of one own edge**: an atomic arm, an
  ordinary own step that consumes no reference to `a` or only spare ones
  (beyond the open temporaries) and frames the holders, a writer edge labelled by the writer family `WrLab`, or a split
  release: its check, charged by the count its test read when the release
  is a temporary's (`.dec rcT`), and its landing, which logs nothing.
- `ScalarFillLab`, **the scalar fill's writer labels**: start, store and
  finish of a fill with a scalar value, log-neutral, the writer component
  `Unit`.
- `TempOwnE`, `TempEnvE`, `TempRunOn`, **the composition**: the spine at
  the phase `Φ × TempPh Wr × List TempEv` (operational phase, accounting,
  log), its own edge the operational one together with a label on the
  same edge, its other threads' edge the operational one keeping the
  accounting, the log and the release projection.
- `relOfUnit`, `relOfR`: the release projections of the two phases.
- `callWriterEntries`: the outstanding slot corrections of the call's
  live writers, the `E` of the sign theorem.

The definitions above are trusted (docs/TRUST.md). No merged definition
changes: `TempRunS`, `GRunS.SeqOn`, `SeqR` and `OwnRel` are used as they
are.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- **The temporary accounting carried along the run** (trusted,
docs/TRUST.md; OPSPLIT 3, OP3-5-TEMP): the open temporaries the call
holds directly (`n`, `TempRunS`'s), its ordinary holders (`S`, objects of
its own in which it has stored temporaries), whether a direct temporary
retain's passed test is open (`inc`, `TempRunS`'s `k`), and the writer
component (`wr`), whose type the writer label family chooses (`Unit` for
the scalar fill). -/
structure TempPh (Wr : Type) where
  n : Nat
  S : List Nat
  inc : Bool
  wr : Wr

/-- **The call's live writer records at the index `W`** (trusted,
docs/TRUST.md; OPSPLIT 3, OP3-5-TEMP): the writers in flight whose
destination is in `W`. -/
def liveWriters (W : List Nat) (g : GState) : List EdgeWriter :=
  g.writers.filter fun w => decide (w.dst ∈ W)

/-- **An own edge is a writer edge of the call's** (trusted,
docs/TRUST.md; OPSPLIT 3, OP3-5-TEMP): the call's live writer records
differ, those at the old index `W` before and those at the successor
index `s.g.callW W s'.g` after (a start, store, settlement, landing or
finish), or, with a writer of the call's live, the edge opens an
increment check (a writer's check, whose landing `seqSlot` pairs with a
writer-record change). -/
def WriterEdge (tid : Nat) (W : List Nat) (s s' : RunState) : Prop :=
  liveWriters (s.g.callW W s'.g) s'.g ≠ liveWriters W s.g ∨
    (liveWriters W s.g ≠ [] ∧ ∃ b, s'.g.pend = .staleCheck tid b :: s.g.pend)

/-- **`TempRunS`'s labelled arms as one-edge labels** (trusted,
docs/TRUST.md; OPSPLIT 3, OP3-5-TEMP): `incImm`, `incCheck`, `incLand`,
`incStale`, `dec`, `store`, `retire` and `dropStored`, each with
`TempRunS`'s premises and updates on `n`, `S`, `inc` and the log, the
own witness `GRunS.seqOwn`'s at the live index `W` (in place of
`TempRunS`'s `cw = ⊥`), and the writer component kept. The arms are pinned
to `TempRunS`'s by `scripts/check_copies.py`.

The `dec` arm, as `TempRunS`'s, is a whole drop of `a` at the count it
found, at any count `decRef` accepts: it still admits a whole drop at a
shared count, alongside the split release (`TempLabel.relCheck`,
`relLand`). That is a superset of what compiled code does on a shared
count, and harmless: the event logged is the drop's own count, and the
sign theorem covers every admitted run. -/
inductive AtomicTempLabel (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (a : Nat) {Wr : Type} :
    List Nat → (Nat → Nat) → (Nat → Nat) → RunState → RunState → TempPh Wr → TempPh Wr →
      List TempEv → Prop
  | incImm {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat} {wr : Wr}
      {o : Obj} :
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → EnvPrimX A c p s.g s'.g →
      (∀ q, c q = 0) → (∀ q, p q = single a q) → s.g.V.heap a = some o →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n + 1, S, false, wr⟩
        [TempEv.ofInc o.1.rc]
  | incCheck {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat}
      {wr : Wr} :
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → PendStepX A c p s.g s'.g →
      s'.g.pend = .staleCheck tid a :: s.g.pend →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n, S, true, wr⟩ []
  | incLand {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat}
      {wr : Wr} :
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → CheckedLand A tid a 1 s.g s'.g →
      (∀ q, c q = 0) → (∀ q, p q = single a q) →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, true, wr⟩ ⟨n + 1, S, false, wr⟩
        [.inc false]
  | incStale {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat}
      {wr : Wr} :
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → StaleSkip A a 1 s.g s'.g →
      (∀ q, c q = 0) → (∀ q, p q = single a q) →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n + 1, S, false, wr⟩
        [.inc true]
  | dec {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat} {wr : Wr}
      {o : Obj} :
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () →
      (∀ q, c q = single a q) → (∀ q, p q = 0) →
      s.g.V.heap a = some o →
      (∃ rc', decRef o.1.rc = some rc' ∧ s'.g.V.heap = s.g.V.heap.setRc a rc') →
      s'.g.L = s.g.L ++ tempEntry a o.1.rc false →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n + 1, S, false, wr⟩ ⟨n, S, false, wr⟩
        [.dec o.1.rc]
  | store {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n k q : Nat} {S : List Nat}
      {wr : Wr} {o' : Obj} :
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () →
      AllocStep A c p s.g s'.g → q ≠ a →
      s.g.V.heap q = none → s'.g.V.heap q = some o' → o'.2.refs.count a = k → 0 < k →
      (∀ q' ∈ S, c q' = 0) →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n + k, S, false, wr⟩ ⟨n, q :: S, false, wr⟩ []
  | retire {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n q : Nat} {S : List Nat}
      {wr : Wr} {o : Obj} :
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → q ∈ S →
      (∀ y, c y = single q y) → s.g.V.heap q = some o → s'.g.V.heap q = none →
      (∀ y, p y = o.2.refs.count y) → (∀ q' ∈ S, q' ≠ q → s'.g.V.heap q' = s.g.V.heap q') →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩
        ⟨n + o.2.refs.count a, S.erase q, false, wr⟩ []
  | dropStored {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n q : Nat} {S : List Nat}
      {wr : Wr} {o oa : Obj} :
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → q ∈ S →
      (∀ y, c y = single q y) → (∀ y, p y = 0) → s.g.V.heap q = some o → s'.g.V.heap q = none →
      0 < o.2.refs.count a →
      (∀ q' ∈ S, q' ≠ q → s'.g.V.heap q' = s.g.V.heap q') →
      s.g.V.heap a = some oa →
      (∃ oa' m, s'.g.V.heap a = some oa' ∧ decN oa.1.rc (o.2.refs.count a + m) = some oa'.1.rc) →
      (∃ L₂, s'.g.L = s.g.L ++ L₂ ∧
        ∀ y, (tempLogSkips a (decLog oa.1.rc (o.2.refs.count a))).count y ≤ L₂.count y) →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n, S.erase q, false, wr⟩
        ((decLog oa.1.rc (o.2.refs.count a)).map fun e => .dec e.2)

/-- **A writer label family's judgement** (trusted, docs/TRUST.md;
OPSPLIT 3, OP3-5-TEMP: the type of `TempLabel`'s writer parameter): for
the tracked `a`, at the live index `W`, an own edge `s → s'` between
operational phases, consuming `c` and producing `p`, takes the
accounting `t` to `t'` and logs the events `ev`. -/
abbrev WrLabel (Φ Wr : Type) : Type :=
  Nat → List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ →
    TempPh Wr → TempPh Wr → List TempEv → Prop

/-- **The temporary label of one own edge** (trusted, docs/TRUST.md;
OPSPLIT 3, OP3-5-TEMP), for the tracked `a`, the operational phase `Φ`
read through its release projection `relOf` (the open release's target,
the count its test read, and whether it is a temporary's), and the writer
label family `WrLab`. Each arm labels the same edge (`W`, the phases, `c`,
`p`, `s`, `s'`) as the operational own edge it is composed with:
- `atomic`: one of `TempRunS`'s arms (`AtomicTempLabel`), no release open
  before or after, no writer edge of the call's;
- `own`: an ordinary own step, no release open before or after, no writer
  edge of the call's, no temporary retain open, consuming no reference
  to `a` or only spare ones (the open temporaries `t.n` still among the
  call's after it, `c a + t.n ≤ s.mine a`: a whole drop of a reference
  the call holds beyond its temporaries, which logs nothing; the first
  disjunct, `TempRunS`'s, so that its runs embed without the accounting
  bound as a premise) and none to a holder,
  producing none to a holder, and leaving the holders' heap entries as
  they are; the accounting and log unchanged. A
  writer settlement or landing changes its record (`WriterEdge`), so it is
  no `own` edge even where it consumes and produces nothing;
- `writer`: a writer edge of the call's, labelled by `WrLab`, no release
  open, no temporary retain open before or after, its events retains
  only. The retain-only clause fits the scalar fill (no events) and the
  pointer fills and copies of TEMPRUNS-PARK (settlements and landings log
  retains); it would need revisiting if a writer edge ever had to log a
  drop;
- `relCheck`: the call's split release check on `b` at the count `rcT` its
  test read (`OwnRel`'s `check`), opening the release `(b, rcT, tag)`,
  with `b` no holder. A temporary's (`tag`): `b = a`, one open temporary
  spent and logged by the count read, `.dec rcT`. Otherwise one of the
  call's other references, beyond its open temporaries when `b = a`,
  nothing logged;
- `relLand`: the landing (`OwnRel`'s `commit` or `final`) of the open
  release on its own target, closing it, nothing logged: a temporary's
  drop was logged at its check. -/
inductive TempLabel (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (a : Nat) (Φ Wr : Type) (relOf : Φ → Option (Nat × Int × Bool))
    (WrLab : WrLabel Φ Wr) :
    List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ →
      TempPh Wr → TempPh Wr → List TempEv → Prop
  | atomic {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
      {ev : List TempEv} :
      relOf φ = none → relOf φ' = none → ¬ WriterEdge tid W s s' →
      AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' t t' ev →
      TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev
  | own {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t : TempPh Wr} :
      relOf φ = none → relOf φ' = none → ¬ WriterEdge tid W s s' →
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → (c a = 0 ∨ c a + t.n ≤ s.mine a) →
      t.inc = false →
      (∀ q ∈ t.S, c q = 0 ∧ p q = 0 ∧ s'.g.V.heap q = s.g.V.heap q) →
      TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t []
  | writer {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
      {ev : List TempEv} :
      relOf φ = none → relOf φ' = none → WriterEdge tid W s s' →
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → t.inc = false → t'.inc = false →
      WrLab a W φ c p s s' φ' t t' ev → (∀ e ∈ ev, e.kind = true) →
      TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev
  | relCheck {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
      {ev : List TempEv} {b : Nat} {rcT : Int} {tag : Bool} :
      OwnRel A tid hf W (.check b rcT) c p s s' →
      relOf φ = none → relOf φ' = some (b, rcT, tag) →
      b ∉ t.S → t.inc = false → t'.inc = false → t'.S = t.S → t'.wr = t.wr →
      (tag = true → b = a ∧ t.n = t'.n + 1 ∧ ev = [.dec rcT]) →
      (tag = false → (b = a → t.n < s.mine a) ∧ t'.n = t.n ∧ ev = []) →
      TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev
  | relLand {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t : TempPh Wr}
      {b : Nat} {rcT : Int} {tag : Bool} :
      relOf φ = some (b, rcT, tag) → relOf φ' = none →
      (tag = true → b = a) → b ∉ t.S → t.inc = false →
      (OwnRel A tid hf W (.commit b) c p s s' ∨ OwnRel A tid hf W (.final b) c p s s') →
      TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t []

/-- **The scalar fill's writer labels** (trusted, docs/TRUST.md;
OPSPLIT 3, OP3-5-TEMP): a step of a fill `w` of the scalar `v`, with no
outstanding slot, whose destination is neither `a` nor a holder, at the
call's index: its start (cursor 0, the destination newly the call's, the
record pushed), a store (the record advanced by `EdgeWriter.stored`), or
its finish (cursor at size, the record erased). It logs nothing and keeps
the accounting; the writer component is `Unit`. -/
def ScalarFillLab (A : AddrProfile) {Φ : Type} : WrLabel Φ Unit :=
  fun a W _ c p s s' _ t t' ev =>
    t' = t ∧ ev = [] ∧ PendStepX A c p s.g s'.g ∧
    ∃ w v, w.op = .fill v ∧ IsScalar v ∧ w.out = [] ∧ w.dst ≠ a ∧ w.dst ∉ t.S ∧
      ((w.cursor = 0 ∧ w.dst ∈ s.g.callW W s'.g ∧ s'.g.pend = .writer w :: s.g.pend) ∨
       (.writer w ∈ s.g.pend ∧ w.dst ∈ W ∧ w.cursor < w.size ∧
          s'.g.pend = s.g.pend.map fun op => if op = .writer w then .writer (w.stored v) else op) ∨
       (.writer w ∈ s.g.pend ∧ w.dst ∈ W ∧ w.cursor = w.size ∧
          s'.g.pend = s.g.pend.erase (.writer w)))

/-- **The labelled run's own edge** (trusted, docs/TRUST.md; OPSPLIT 3,
OP3-5-TEMP): the operational own edge `OwnE` between the operational
phases, together with a label `Lab` of the same edge taking the
accounting along and appending its events to the log. -/
def TempOwnE {Φ Wr : Type}
    (OwnE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop)
    (Lab : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ →
      TempPh Wr → TempPh Wr → List TempEv → Prop) :
    List Nat → Φ × TempPh Wr × List TempEv → (Nat → Nat) → (Nat → Nat) → RunState → RunState →
      Φ × TempPh Wr × List TempEv → Prop :=
  fun W x c p s s' x' =>
    OwnE W x.1 c p s s' x'.1 ∧ ∃ ev, Lab W x.1 c p s s' x'.1 x.2.1 x'.2.1 ev ∧ x'.2.2 = x.2.2 ++ ev

/-- **The labelled run's other threads' edge** (trusted, docs/TRUST.md;
OPSPLIT 3, OP3-5-TEMP): the operational condition `EnvE`, the accounting
and the log unchanged, the release projection unchanged, and, while a
release of the call's is open, the call's releases left alone
(`RelFrame`). -/
def TempEnvE {Φ Wr : Type} (tid : Nat)
    (EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop)
    (relOf : Φ → Option (Nat × Int × Bool)) :
    List Nat → Φ × TempPh Wr × List TempEv → (Nat → Nat) → (Nat → Nat) → RunState → RunState →
      Φ × TempPh Wr × List TempEv → Prop :=
  fun W x c p s s' x' =>
    EnvE W x.1 c p s s' x'.1 ∧ x'.2.1 = x.2.1 ∧ x'.2.2 = x.2.2 ∧
      relOf x'.1 = relOf x.1 ∧ (relOf x.1 ≠ none → RelFrame tid s s')

/-- **The labelled temporary run** (trusted, docs/TRUST.md; OPSPLIT 3,
OP3-5-TEMP): the spine `GRunS.SeqOn` at the phase
`Φ × TempPh Wr × List TempEv` (the operational phase, the accounting and
the log), its own edge the operational `OwnE` labelled by `TempLabel` at
the release projection `relOf` and the writer family `WrLab`, its other
threads' edge `TempEnvE`. The label judgement is fixed here, not a
parameter: the run's theorems take the writer family's obligations for
this same `WrLab`. -/
abbrev TempRunOn (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (a : Nat) (Φ : Type)
    (OwnE EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop)
    (relOf : Φ → Option (Nat × Int × Bool)) (Wr : Type) (WrLab : WrLabel Φ Wr) :
    List Nat → Φ × TempPh Wr × List TempEv → RunState → List RunStep →
      Φ × TempPh Wr × List TempEv → Prop :=
  GRunS.SeqOn A Ψ (Φ × TempPh Wr × List TempEv)
    (TempOwnE OwnE (TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab)) (TempEnvE tid EnvE relOf)
    Q P tid hf

/-- **The outstanding slot corrections of the call's live writers**
(trusted, docs/TRUST.md; OPSPLIT 3, OP3-5-TEMP): the entries
(`EdgeWriter.entries`, one `edgeInc` per outstanding slot, at the slot's
target) of the writers whose destination is in `W`. `ledgerAt` of them at
`a` is minus the number of the call's outstanding slots to `a`. -/
def callWriterEntries (W : List Nat) (g : GState) : List InFlight :=
  (liveWriters W g).flatMap (EdgeWriter.entries g)

/-- **The release projection of the trivial phase** (trusted,
docs/TRUST.md; OPSPLIT 3, OP3-5-TEMP): never a release open. -/
def relOfUnit : Unit → Option (Nat × Int × Bool) := fun _ => none

/-- **The release projection of `PhaseR`** (trusted, docs/TRUST.md;
OPSPLIT 3, OP3-5-TEMP): the open release's target, the count its test
read and its temporary label (`true`: a temporary of the tracked argument
being released). -/
def relOfR : PhaseR → Option (Nat × Int × Bool)
  | .idle => none
  | .rel b rcT tag => some (b, rcT, tag)

end LeanObjectModel
