/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallLiftI
import LeanObjectModelTests.LiftP

/-!
# The code contract at a run index `P` (SC-2P (3))

Non-vacuity of `ILiftsAtP.codeRunsAt` and `CodeRunsAtP.runMut` at
`P ≠ ⊥`, on `LiftP.lean`'s state: the multi-threaded ref `g` (`0x100`),
in the run index `P₃`, among the objects the call's own steps protect
(`LiftP.Q₀g`, so `g ∈ Q₀ ∩ P`). The code `setSpecI` of one scalar
argument returns it; sequentially it changes nothing, and among other
threads another thread may set `g` during it (`LiftP.step`, a
`SharedWrite` of `g`), observed as the other threads' event. Its
contract at `P₃` (`ILiftsAtP`) gives the code's run (`CodeRunsAtP`),
and the run's frame (`CodeRunsAtP.runMut`) relates `g` by a `SharedRun`
to the other thread's body, which no `Rely` step reaches. `Nest` is the
callee's run of the same write at its caller's `P`, at the callee's
policy (the caller's level pushed), resumed and nested in the caller's
(`OtherStepP.resume`, `GRun.nestInPlaceP`).

`BotUses` elaborates `⊥` uses of the names that were `type_of%` aliases
and now state the theorems at a general `P`: `CodeRunsAtP.run`,
`ILiftsAtP.codeRunsAt`, `ILiftsAtP.codeRunIdle`, `OtherStepP.resume`,
`DisciplineP.callee`.
-/

namespace LeanObjectModelTests.CodeRunP

open LeanObjectModel LeanObjectModelTests
open LeanObjectModelTests.RelySteps.RefSwapRetained (g₀ hf)
open LeanObjectModelTests.RelySteps.RefSet (g₁ c p)
open LeanObjectModelTests.EnvStepP.NonVacuousRef (Q₃ P₃)
open LeanObjectModelTests.CallLiftI.Release (argRefs_box0)
open LeanObjectModelTests.LiftP (σ σ' step disc laid ht Q₀g hQ₀g hMg)

private abbrev A : AddrProfile := .aarch64_va48

/-- A code of one argument, a scalar, which it returns: sequentially it
changes nothing; among other threads, from `LiftP`'s view, another
thread may set `g` during it, observed as the other threads' event. -/
def setSpecI : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r] ∧ IsScalar r ∧ V' = V ∧ rd' = rd
    | .abort => False
  ExecI args V rd io
    | .ok (r, V', rd') => args = [r] ∧ IsScalar r ∧
        (io = ⟨[], none⟩ ∧ V' = V ∧ rd' = rd ∨
          io = ⟨[.env V' rd'], none⟩ ∧ V = σ.g.V ∧ rd = σ.g.rd ∧ V' = σ'.g.V ∧ rd' = σ'.g.rd)
    | .abort => False

/-- **Legal among other threads**: its sequential execution, no event,
the one among other threads with no other thread's event; the other,
the other threads' event, its end the entry with the event's view and
bytes; both holding nothing, the result a scalar. -/
theorem setLegalI (E : RuntimeEnv A) (V : AllocView) (rd : ByteReader) :
    setSpecI.LegalI E [box 0] V rd := by
  refine ⟨fun obs out hx => ?_, fun io out hx => ?_⟩
  · match out, hx with
    | .ok (r, V', rd'), ⟨e, h1, h2, h3, h4⟩ =>
      subst e; exact ⟨⟨h1, h2, .inl ⟨rfl, h3, h4⟩⟩, trivial, fun _ h => nomatch h⟩
    | .abort, h => exact h.elim
  · match out, hx with
    | .ok (r, V', rd'), hx' =>
      obtain ⟨h1, -, hio⟩ := hx'
      simp only [List.cons.injEq, and_true] at h1
      subst h1
      rcases hio with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩
      · refine ⟨⟨by decide, rfl, _, .nil _, rfl, rfl, funext argRefs_box0, rfl, rfl⟩, ?_⟩
        simp [ICallObs.demand, ICallObs.requests, CallEvent.requests]
      · refine ⟨⟨by decide, rfl, _, .env (.nil _), rfl, rfl, funext argRefs_box0, rfl, rfl⟩, ?_⟩
        simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request]
    | .abort, h => exact h.elim

/-- **Its contract among other threads at `P₃`**, from `LiftP`'s state,
at any objects `Q₀` the code's own steps protect (it has no own step):
the sequential execution ends at the entry; the
other's event is any other threads' step at `P₃` to the set's view and
bytes, after which the call's marking is still idle. -/
theorem setLifts (E : RuntimeEnv A) {Q₀ : Nat → Prop} :
    ILiftsAtP A [] Q₀ Q₃ P₃ hf E σ setSpecI [box 0] σ.g.V σ.g.rd (fun _ _ => True) := by
  intro _ _ _ hidle _ _ _ _ _
  refine ⟨setLegalI E σ.g.V σ.g.rd, fun io g V₂ rd₂ hex => ?_⟩
  obtain ⟨hg, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -, rfl, rfl⟩⟩ := hex
  all_goals simp only [List.cons.injEq, and_true] at hg
  all_goals subst hg
  · exact ⟨hidle, trivial⟩
  · intro c' p' τ hO _ _ _ _ _
    have hidle' : τ.g.CallIdle := GState.callIdle_of_filter (by rw [hO.callMarks]; rfl)
    exact ⟨hidle', trivial⟩

theorem hm : σ.mine = argRefs [box 0] := funext fun q => by
  show 0 = _; rw [argRefs_box0]; simp [resultRefs, box_isScalar]

theorem hmt : ∀ b, ¬ σ.mineTok b := fun _ h => h

/-- The execution among other threads with the other thread's set. -/
theorem hexSet : setSpecI.ExecI [box 0] σ.g.V σ.g.rd ⟨[.env σ'.g.V σ'.g.rd], none⟩
    (.ok (box 0, σ'.g.V, σ'.g.rd)) :=
  ⟨rfl, box_isScalar 0, .inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The code's run at `P₃`, framed**: the contract gives the code's
run (`ILiftsAtP.codeRunsAt`); along the other thread's set (`IEnvStepsP`)
the run of the set execution (`CodeRunsAtP.runMut`) relates `g`, of
`Q₀ ∩ P`, by a `SharedRun false` from `g₀` to the set's body, which
differs: a change no `Rely` step makes. -/
example (E : RuntimeEnv A) : ∃ o o', σ.g.V.heap 0x100 = some o ∧ o' = (g₀.1, g₁.2) ∧
    o'.2 ≠ o.2 ∧ SharedRun false (hf 0x100) o o' := by
  have hR := ILiftsAtP.codeRunsAt hQ₀g hMg (setLifts E)
  obtain ⟨-, -, t, -, htV, -, -, -, -, -, -, -, -, h8⟩ :=
    CodeRunsAtP.runMut hQ₀g hMg hR disc laid ht (GState.callIdle_nil rfl) rfl rfl hm hmt trivial
      _ _ _ _ hexSet ⟨c, p, σ', step, rfl, rfl, fun _ _ _ => trivial⟩
  obtain ⟨o, o', ho, ho', hr⟩ := h8 0x100 (.inr rfl) rfl
  rw [htV] at ho'
  rw [show σ'.g.V.heap 0x100 = some (g₀.1, g₁.2) from rfl] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨g₀, _, rfl, rfl, by decide, hr⟩

/-- **With `g` lent instead** (`LiftP.Q₀`: `g` of `Q \ Q₀`, and in `P`):
the same code's run (`CodeRunsAtP.runMut`) relates `g` by a `LentRun`
from `g₀` to the set's body, which differs. -/
example (E : RuntimeEnv A) : ∃ o o', σ.g.V.heap 0x100 = some o ∧ o' = (g₀.1, g₁.2) ∧
    o'.2 ≠ o.2 ∧ LentRun (hf 0x100) o o' := by
  have hR := ILiftsAtP.codeRunsAt LiftP.hQ₀ LiftP.hM (setLifts E)
  obtain ⟨-, -, t, -, htV, -, -, -, -, -, -, -, h7, -⟩ :=
    CodeRunsAtP.runMut LiftP.hQ₀ LiftP.hM hR disc laid ht (GState.callIdle_nil rfl) rfl rfl hm hmt
      trivial _ _ _ _ hexSet ⟨c, p, σ', step, rfl, rfl, fun _ _ _ => trivial⟩
  obtain ⟨o, o', ho, ho', hr⟩ := h7 0x100 (.inr rfl) (by decide)
  rw [htV] at ho'
  rw [show σ'.g.V.heap 0x100 = some (g₀.1, g₁.2) from rfl] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨g₀, _, rfl, rfl, by decide, hr⟩

/-! ## The callee's run nested in its caller's, at the caller's `P`

A callee called from `σ` with no reference passed (`a₀`), its frame the
caller's (`RunState.calleeHf`), its policy the caller's level pushed
(`[(Q₃, hf)]`): the other thread's write of `g` is a step of theirs at
the callee's frame and policy (`stepC`, its exchange `RefSwapOK` keeping
the retention at both levels, the callee's and the caller's). Resumed
(`OtherStepP.resume`), it is the caller's step at `P`, retention under the
caller's policy kept; nested (`GRun.nestInPlaceP`), the callee's run
relates `g`, of `Q₀ ∩ P` at the caller's frame, by a `SharedRun false` to
a body no `Rely` step reaches. -/

namespace Nest

open LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps.RefSwapRetained (reach_v hl held_eq)
open LeanObjectModelTests.RelySteps.RefSet (c_eq)
open LeanObjectModelTests.MarkEvent.SwapLift (writes)

/-- No reference passed. -/
def a₀ : Nat → Nat := fun _ => 0

theorem ha : ∀ q, a₀ q ≤ σ.mine q := fun _ => Nat.le_refl _

/-- The callee's frame is the caller's: the caller passes nothing and holds nothing. -/
theorem hfe : σ.calleeHf hf a₀ = hf := funext fun _ => rfl

/-- The callee's state after the other thread's write: `σ'`'s heap and bytes. -/
def τC : RunState := { σ.callee a₀ with g := σ'.g }

/-- **The exchange keeps the retention at the callee's policy**: both
levels, the callee's `(Q₃, hf)` and the caller's pushed one `(Q₃, R)`. -/
theorem swapOKR (R : Nat → Nat) : RefSwapOK [(Q₃, R)] Q₃ hf c σ.g 0x100 g₀ g₁.2 :=
  ⟨⟨16, [1], rfl⟩, by decide,
    fun y z hy hz => by
      rw [c_eq] at hy
      by_cases e : y = 0x80
      · subst e; obtain rfl := reach_v hz
        exact ⟨LeanObjectModelTests.RelySteps.box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
      · simp [e] at hy,
    fun P R hm a oa hP _ _ _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hP with rfl | rfl <;> exact .root (by decide),
    fun _ op h => nomatch h⟩

/-- The other thread's write of `g` as a global step at the callee's
policy: `LiftP.step`'s, its exchange kept at both levels (`swapOKR`). -/
theorem hw (R : Nat → Nat) : EnvStepP A [(Q₃, R)] Q₃ P₃ hf c p σ.g σ'.g := by
  have hv : σ.g.V.heap 0x100 = some g₀ := rfl
  refine .write (x := 0x100) (o := g₀) (b := g₁.2) hv .ref
      (fun h => by cases h) (fun h => h.resolve_left (by decide)) (.inr (.inr (swapOKR R))) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => ?_) writes (fun _ => by decide) rfl rfl (.inr (by decide)) rfl rfl
      (fun _ _ h => by cases h)
  · show c y ≤ heldOf hl y
    rw [c_eq, held_eq]; (repeat' split) <;> omega
  · rw [c_eq] at hy
    by_cases e : y = 0x80
    · subst e; exact ⟨LeanObjectModelTests.RelySteps.box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
    · simp [e] at hy

/-- **The other thread's write, a step of theirs at the callee's frame
and policy**: `LiftP.step`'s other clauses read the global states, the
references and the tokens, which the callee's entry shares with `σ`
(no reference, no token of its own; its frame's tokens the caller's,
none). -/
theorem stepR (R : Nat → Nat) : OtherStepP A [(Q₃, R)] Q₃ P₃ hf c p (σ.callee a₀) τC :=
  { step with
    step := hw R
    hfTok_eq := rfl
    tokens := fun _ h => by rcases h with h | h | h <;> exact h.elim }

/-- The same at the callee's frame, the caller's level `(Q₃, hf)` pushed. -/
theorem stepC : OtherStepP A [(Q₃, hf)] Q₃ P₃ (σ.calleeHf hf a₀) c p (σ.callee a₀) τC := by
  rw [hfe]; exact stepR hf

/-- **Resumed, it is the caller's step at `P`** (`OtherStepP.resume`):
the retention the callee's policy keeps is the caller's. -/
example : OtherStepP A [] Q₃ P₃ hf c p σ (σ.resume a₀ τC) := by
  have h := stepC.resume (fun _ h => h) rfl
  rwa [RunState.resume_callee ha] at h

/-- **The nested run relates a protected ref of `P` by a `SharedRun` at
the caller's frame** (`GRun.nestInPlaceP`): the callee's run of the
other thread's write, at the callee's policy, is the caller's, and `g`,
of `Q₀ ∩ P`, is related by a `SharedRun false` from `g₀` to the ref
holding `v`, whose body differs. -/
example : ∃ o o', σ.g.V.heap 0x100 = some o ∧ o' = (g₀.1, g₁.2) ∧ o'.2 ≠ o.2 ∧
    SharedRun false (hf 0x100) o o' := by
  have hrun : GRun (OwnStepM A [(Q₃, hf)] Q₀g Q₃ (σ.calleeHf hf a₀))
      (OtherStepP A [(Q₃, hf)] Q₃ P₃ (σ.calleeHf hf a₀)) (fun _ => 0) (fun _ => 0) (σ.callee a₀) τC :=
    .env stepC (.done _)
  obtain ⟨-, -, -, -, h8⟩ := GRun.nestInPlaceP disc ha (GState.callIdle_nil rfl) hQ₀g hMg hrun
  obtain ⟨o, o', ho, ho', hr⟩ := h8 0x100 (.inr rfl) rfl
  rw [show τC.g.V.heap 0x100 = some (g₀.1, g₁.2) from rfl] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨g₀, _, rfl, rfl, by decide, hr⟩

/-- **With `g` lent instead** (`LiftP.Q₀`): the nested run relates it by
a `LentRun` at the caller's frame to the changed body. -/
example : ∃ o o', σ.g.V.heap 0x100 = some o ∧ o' = (g₀.1, g₁.2) ∧ o'.2 ≠ o.2 ∧
    LentRun (hf 0x100) o o' := by
  have hrun : GRun (OwnStepM A [(Q₃, hf)] LiftP.Q₀ Q₃ (σ.calleeHf hf a₀))
      (OtherStepP A [(Q₃, hf)] Q₃ P₃ (σ.calleeHf hf a₀)) (fun _ => 0) (fun _ => 0) (σ.callee a₀) τC :=
    .env stepC (.done _)
  obtain ⟨-, -, -, h6, -⟩ := GRun.nestInPlaceP disc ha (GState.callIdle_nil rfl) LiftP.hQ₀ LiftP.hM hrun
  obtain ⟨o, o', ho, ho', hr⟩ := h6 0x100 (.inr rfl) (by decide)
  rw [show τC.g.V.heap 0x100 = some (g₀.1, g₁.2) from rfl] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨g₀, _, rfl, rfl, by decide, hr⟩

/-! ### A caller frame distinct from the callee's

The caller `σc` holds the box's reference itself and its frame `hf0`
nothing; it passes nothing, so the callee's frame (`σc.calleeHf hf0 a₀`)
is the reference the caller keeps over the call, `hf`, and the callee's
entry is `σ.callee a₀`, its policy `[(Q₃, hf0)]`. The callee's step
(`stepR hf0`) resumes to the caller's at its own frame and policy: the
caller's run from `σc`, at the end of which it holds its reference to
the box again, relates `g` by a `SharedRun` at the caller's frame. -/

open LeanObjectModelTests.RelySteps.RefSwapRetained (l hf_eq)

/-- The caller: `σ`'s global state, holding the box's reference itself. -/
def σc : RunState := ⟨σ.g, hf, fun _ => False, fun _ => False⟩

/-- The caller's frame holds nothing. -/
def hf0 : Nat → Nat := fun _ => 0

theorem discC₀ : Discipline Q₃ hf0 σc where
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show hf q + 0 ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show hf q + 0 ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by rcases ha with rfl | rfl <;> exact .root (by decide)
  owned a o ha ho h := by rcases ha with rfl | rfl <;> cases ho <;> exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σc, σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σc, σ]) fun _ _ => by simp [σc, σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem discC : DisciplineP Q₃ P₃ hf0 σc := discC₀.monoP fun _ h => h.elim

/-- The callee's frame is the reference the caller keeps over the call. -/
theorem hfc : σc.calleeHf hf0 a₀ = hf := funext fun q => show 0 + (hf q - 0) = hf q by omega

/-- **The callee's step at its frame and policy, resumed at the caller's
distinct frame, and nested** (`GRun.nestInPlaceP`): a run of the
caller's frame `hf0` and policy `[]` from `σc`, at whose end the caller
holds its reference to the box again, relating `g`, of `Q₀ ∩ P`, by a
`SharedRun false` at the caller's frame to a changed body. -/
example : ∃ t, GRun (OwnStepM A [] Q₀g Q₃ hf0) (OtherStepP A [] Q₃ P₃ hf0)
      (fun _ => 0) (fun _ => 0) σc t ∧ t.mine 0x40 = 1 ∧
    ∃ o o', σc.g.V.heap 0x100 = some o ∧ t.g.V.heap 0x100 = some o' ∧ o'.2 ≠ o.2 ∧
      SharedRun false (hf0 0x100) o o' := by
  have hstep : OtherStepP A [(Q₃, hf0)] Q₃ P₃ (σc.calleeHf hf0 a₀) c p (σc.callee a₀) τC := by
    rw [hfc]; exact stepR hf0
  have hrun : GRun (OwnStepM A [(Q₃, hf0)] Q₀g Q₃ (σc.calleeHf hf0 a₀))
      (OtherStepP A [(Q₃, hf0)] Q₃ P₃ (σc.calleeHf hf0 a₀)) (fun _ => 0) (fun _ => 0)
      (σc.callee a₀) τC :=
    .env hstep (.done _)
  have hMc : ∀ x, Q₃ x → ¬ Q₀g x → 0 < hf0 x := fun _ hx h0 => absurd hx h0
  obtain ⟨hr, -, -, -, h8⟩ :=
    GRun.nestInPlaceP discC (fun _ => Nat.zero_le _) (GState.callIdle_nil rfl) hQ₀g hMc hrun
  obtain ⟨o, o', ho, ho', hs⟩ := h8 0x100 (.inr rfl) rfl
  refine ⟨_, hr, ?_, o, o', ho, ho', ?_, hs⟩
  · show 0 + (hf 0x40 - 0) = 1
    rw [hf_eq]; rfl
  · rw [show τC.g.V.heap 0x100 = some (g₀.1, g₁.2) from rfl] at ho'; cases ho'
    rw [show σc.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
    decide

end Nest

/-! ## The redefined dot names, used at `P = ⊥` -/

section BotUses

variable {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat}

/-- `CodeRunsAtP.run` on `CodeRunsAt`, `Discipline` and `IEnvSteps`
hypotheses, at its `⊥` conclusion (`OtherStep`). -/
example {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop}
    (h : CodeRunsAt A Ψ Q₀ Q hf κ spec xs V rd P) (hd : Discipline Q hf κ) (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂)))
    (hE : IEnvSteps A Ψ Q₀ Q hf κ (CallState.entry xs V rd) io.events) :
    ∃ c p t, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t :=
  CodeRunsAtP.run h hd hl ht hidle hV hrd hm hmt hpre io g V₂ rd₂ hex hE

/-- The same by dot notation, on a hypothesis of the unfolded type. -/
example {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop}
    (h : CodeRunsAtP A Ψ Q₀ Q (fun _ => False) hf κ spec xs V rd P) (hd : Discipline Q hf κ)
    (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂)))
    (hE : IEnvSteps A Ψ Q₀ Q hf κ (CallState.entry xs V rd) io.events) :
    ∃ c p t, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t :=
  h.run hd hl ht hidle hV hrd hm hmt hpre io g V₂ rd₂ hex hE

/-- `ILiftsAtP.codeRunsAt` on an `ILiftsAt` hypothesis, at its `⊥`
conclusion (`CodeRunsAt`), and by dot notation on the unfolded type. -/
example {E : RuntimeEnv A} {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView}
    {rd : ByteReader} {P : Nat → RunState → Prop} (hQ₀ : ∀ x, Q₀ x → Q x)
    (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) (h : ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P) :
    CodeRunsAt A Ψ Q₀ Q hf κ spec xs V rd P :=
  ILiftsAtP.codeRunsAt hQ₀ hM h

example {E : RuntimeEnv A} {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView}
    {rd : ByteReader} {P : Nat → RunState → Prop} (hQ₀ : ∀ x, Q₀ x → Q x)
    (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : ILiftsAtP A Ψ Q₀ Q (fun _ => False) hf E κ spec xs V rd P) :
    CodeRunsAt A Ψ Q₀ Q hf κ spec xs V rd P :=
  h.codeRunsAt hQ₀ hM

/-- `ILiftsAtP.codeRunIdle` on `ILiftsAt` and `Discipline` hypotheses, at
its `⊥` conclusion. -/
example {E : RuntimeEnv A} {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView}
    {rd : ByteReader} {P : Nat → RunState → Prop} (hQ₀ : ∀ x, Q₀ x → Q x)
    (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P) (hd : Discipline Q hf κ) (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂))) {tr : List CallState}
    (hev : io.events = tr.map .own) :
    ∃ c p t, GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
        (OtherStep A Ψ Q hf) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t :=
  ILiftsAtP.codeRunIdle hQ₀ hM h hd hl ht hidle hV hrd hm hmt hpre io g V₂ rd₂ hex hev

/-- `OtherStepP.resume` on an `OtherStep` hypothesis, at its `⊥`
conclusion, and by dot notation on the unfolded type. -/
example {Q' : Nat → Prop} {c p : Nat → Nat} {σ : RunState} {a : Nat → Nat} {t t' : RunState}
    (hQ : ∀ x, Q x → Q' x) (h : OtherStep A ((Q, hf) :: Ψ) Q' (σ.calleeHf hf a) c p t t')
    (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    OtherStep A Ψ Q hf c p (σ.resume a t) (σ.resume a t') :=
  OtherStepP.resume hQ h hht

example {Q' : Nat → Prop} {c p : Nat → Nat} {σ : RunState} {a : Nat → Nat} {t t' : RunState}
    (hQ : ∀ x, Q x → Q' x)
    (h : OtherStepP A ((Q, hf) :: Ψ) Q' (fun _ => False) (σ.calleeHf hf a) c p t t')
    (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    OtherStep A Ψ Q hf c p (σ.resume a t) (σ.resume a t') :=
  h.resume hQ hht

/-- `DisciplineP.callee` on a `Discipline` hypothesis, at its `⊥`
conclusion, and by dot notation on the unfolded type. -/
example {σ : RunState} {a : Nat → Nat} (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q)
    (hidle : σ.g.CallIdle) : Discipline Q (σ.calleeHf hf a) (σ.callee a) :=
  DisciplineP.callee hd ha hidle

example {σ : RunState} {a : Nat → Nat} (hd : DisciplineP Q (fun _ => False) hf σ)
    (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle) :
    Discipline Q (σ.calleeHf hf a) (σ.callee a) :=
  hd.callee ha hidle

end BotUses

end LeanObjectModelTests.CodeRunP
