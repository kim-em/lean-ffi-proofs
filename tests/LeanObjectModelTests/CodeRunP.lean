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

`Nest.Frame`'s last section is `ILiftsAtP.codeRunIdle` at `P₃` with an
own step, the call's drop of `g` (`lean_dec_ref`), on two entries: one
with another thread's get window open on `g`, of the discipline at `P₃`
and of none at `⊥` for `Q₃` (so with `g` protected only the statement at
`P₃` applies), and one
with `g` single-threaded at count 2, where the drop's domain holds at
`LiftP.Q₀` (`g` lent) and fails at `Q₀g` (`g` protected), so the
contract does.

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
levels, the callee's `(Q₃, hf)` and the caller's pushed one `(Q₃, hf)`. -/
theorem swapOKC : RefSwapOK [(Q₃, hf)] Q₃ hf c σ.g 0x100 g₀ g₁.2 :=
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
policy: `LiftP.step`'s, its exchange kept at both levels (`swapOKC`). -/
theorem hw : EnvStepP A [(Q₃, hf)] Q₃ P₃ hf c p σ.g σ'.g := by
  have hv : σ.g.V.heap 0x100 = some g₀ := rfl
  refine .write (x := 0x100) (o := g₀) (b := g₁.2) hv .ref
      (fun h => by cases h) (fun h => h.resolve_left (by decide)) (.inr (.inr swapOKC)) rfl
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
theorem stepR : OtherStepP A [(Q₃, hf)] Q₃ P₃ hf c p (σ.callee a₀) τC :=
  { step with
    step := hw
    hfTok_eq := rfl
    tokens := fun _ h => by rcases h with h | h | h <;> exact h.elim }

/-- The same at the callee's frame, the caller's level `(Q₃, hf)` pushed. -/
theorem stepC : OtherStepP A [(Q₃, hf)] Q₃ P₃ (σ.calleeHf hf a₀) c p (σ.callee a₀) τC := by
  rw [hfe]; exact stepR

/-- **Resumed, it is the caller's step at `P`** (`OtherStepP.resume`):
the retention the callee's policy keeps is the caller's. -/
example : OtherStepP A [] Q₃ P₃ hf c p σ (σ.resume a₀ τC) := by
  have h := stepC.resume (fun _ h => h) rfl
  rwa [RunState.resume_callee ha] at h

/-- **The nested run relates a protected ref of `P` by a `SharedRun` at
the caller's frame** (`GRun.nestInPlaceP`): the callee's run of the
other thread's write, at the callee's policy, is the caller's, and `g`,
of `Q₀ ∩ P`, is related by a `SharedRun false` from `g₀` to the ref
holding `v`, whose body differs; the returned run is under the caller's policy `[]`
from `σ`, the discipline at `P` holding at its end. -/
example : GRun (OwnStepM A [] Q₀g Q₃ hf) (OtherStepP A [] Q₃ P₃ hf) (fun _ => 0) (fun _ => 0)
      σ (σ.resume a₀ τC) ∧ DisciplineP Q₃ P₃ hf (σ.resume a₀ τC) ∧
    ∃ o o', σ.g.V.heap 0x100 = some o ∧ o' = (g₀.1, g₁.2) ∧ o'.2 ≠ o.2 ∧
      SharedRun false (hf 0x100) o o' := by
  have hrun : GRun (OwnStepM A [(Q₃, hf)] Q₀g Q₃ (σ.calleeHf hf a₀))
      (OtherStepP A [(Q₃, hf)] Q₃ P₃ (σ.calleeHf hf a₀)) (fun _ => 0) (fun _ => 0) (σ.callee a₀) τC :=
    .env stepC (.done _)
  obtain ⟨hr0, hd0, -, -, h8⟩ := GRun.nestInPlaceP disc ha (GState.callIdle_nil rfl) hQ₀g hMg hrun
  obtain ⟨o, o', ho, ho', hr⟩ := h8 0x100 (.inr rfl) rfl
  rw [show τC.g.V.heap 0x100 = some (g₀.1, g₁.2) from rfl] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨hr0, hd0, g₀, _, rfl, rfl, by decide, hr⟩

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

`RefSwapRetained`'s heap with one more reference to `g` (count `-3`,
`hl₃`): the caller `σc` holds it itself (`mc`), its frame `hf` the box's
and one of `g`'s, and the other thread the third. The caller passes
nothing and keeps its reference over the call, so the callee's frame
(`σc.calleeHf hf a₀`, `hf2`) holds two references to `g` and its policy
is `[(Q₃, hf)]`. The other thread's write of `g` is a step of theirs at
that frame and policy (`stepD`, its exchange keeping the retention at
both levels); resumed and nested, it is a run of the caller's frame `hf`
and policy `[]` from `σc`, at whose end the caller holds its reference
to `g` again, relating `g`, of `Q₀ ∩ P`, by a `SharedRun false` at the
caller's frame to a changed body. -/

namespace Frame

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.RelySteps.RefSwapRetained (hf_eq)
open LeanObjectModelTests.RelySteps.RefSet (p_eq)

/-- `g` with three references. -/
def g₃ : Obj := (⟨-3, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

def l₃ : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, g₃)]

def hl₃ : List (Nat × Nat) := [(0x40, 1), (0x80, 1), (0x100, 3)]

/-- After the write: `g` holds `v`, re-encoded. -/
def l₃' : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, (g₃.1, g₁.2))]

def V₃ : AllocView := ⟨.ofList l₃, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

/-- The caller's own reference, to `g` (in the last section, the call's
argument reference to it). -/
def mc : Nat → Nat := fun y => if y = 0x100 then 1 else 0

/-- The caller: holding one reference to `g` itself. -/
def σc : RunState :=
  ⟨⟨V₃, readerOf l₃, heldOf hl₃, [], [], [], [], [], [], []⟩, mc,
      fun _ => False, fun _ => False, none⟩

/-- The callee's state after the other thread's write. -/
def τ₃ : RunState :=
  { σc.callee a₀ with
    g := ⟨{ V₃ with heap := V₃.heap.set 0x100 (g₃.1, g₁.2) }, readerOf l₃',
      fun y => heldOf hl₃ y + p y - c y, [], [], [], [], [], [], []⟩ }

/-- The callee's frame: the caller's and the reference the caller keeps. -/
def hf2 : Nat → Nat := fun y => hf y + mc y

theorem held₃_eq (y : Nat) : heldOf hl₃ y =
    (if y = 0x40 then 1 else 0) + (if y = 0x80 then 1 else 0) + if y = 0x100 then 3 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x80
    · subst h2; decide
    · by_cases h3 : y = 0x100
      · subst h3; decide
      · simp [heldOf, hl₃, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
          h1, h2, h3]

theorem V₃_heap {x : Nat} {o : Obj} (h : V₃.heap x = some o) :
    (x = 0x40 ∧ o = box (-1)) ∨ (x = 0x80 ∧ o = box (-1)) ∨ (x = 0x100 ∧ o = g₃) := by
  simp only [V₃, l₃, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

/-- **The heap laid out by its encoding.** -/
theorem wf₃ : V₃.WF A (readerOf l₃) := by
  have hok : HeapListOK A l₃ := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₃, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₃_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem laid₃ : σc.Laid A hf := RunState.Laid.of_laid wf₃.laid

theorem writes₃ : WritesOnly (readerOf l₃) (readerOf l₃') 0x100 g₃.extent := fun x hx => by
  have e1 : g₃.encode.length = 16 := by decide
  have e2 : (Obj.encode (g₃.1, g₁.2)).length = 16 := by decide
  have e3 : g₃.extent = 16 := rfl
  show readerOf l₃' x = readerOf l₃ x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, l₃, l₃', List.find?, h]
  · have h1 : ¬ x < 256 + g₃.encode.length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (g₃.1, g₁.2)).length := by omega
    simp [readerOf, l₃, l₃', List.find?, h1, h2]

theorem heap₃_ne {x : Nat} (e : x ≠ 0x100) : τ₃.g.V.heap x = (σc.callee a₀).g.V.heap x := by
  show (if x = 0x100 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h e

theorem changed₃ {x : Nat} (hx : (σc.callee a₀).g.Changed τ₃.g x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := τ₃.g) laid₃.1 (a := 0x100) rfl (Nat.le_refl _) writes₃ hx
    with h | h
  · exact Classical.byContradiction fun e => h (heap₃_ne e)
  · exact h

/-- What `v` reaches is itself: a box has no fields. -/
theorem reach₃ {z : Nat} (h : OwnedReach σc.g.V.heap σc.g.L (fun _ => True) (· = 0x80) z) :
    z = 0x80 := by
  induction h with
  | root h => exact h
  | edge _ ho hlt _ ih =>
    subst ih; cases ho; simp [LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt

theorem discC₀ : Discipline Q₃ hf σc where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l₃) (hl := hl₃) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show (if q = 0x100 then 1 else 0) + hf q ≤ heldOf hl₃ q
    rw [hf_eq, held₃_eq]; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show (if q = 0x100 then 1 else 0) + hf q ≤ heldOf hl₃ q
    rw [hf_eq, held₃_eq]; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l₃
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by rcases ha with rfl | rfl <;> exact .root (by decide)
  owned a o ha ho h := by rcases ha with rfl | rfl <;> cases ho <;> exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σc])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σc]) fun _ _ => by simp [σc]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem discC : DisciplineP Q₃ P₃ hf σc := discC₀.monoP fun _ h => h.elim

theorem hfc : σc.calleeHf hf a₀ = hf2 := funext fun q => show hf q + (mc q - 0) = hf q + mc q by
  rw [Nat.sub_zero]

/-- The exchange at the callee's frame keeps the retention at both
levels, the callee's `(Q₃, hf2)` and the caller's `(Q₃, hf)`. -/
theorem swapOKD : RefSwapOK [(Q₃, hf)] Q₃ hf2 c σc.g 0x100 g₃ g₁.2 :=
  ⟨⟨16, [1], rfl⟩, by decide,
    fun y z hy hz => by
      rw [c_eq] at hy
      by_cases e : y = 0x80
      · subst e; obtain rfl := reach₃ hz
        exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
      · simp [e] at hy,
    fun P R hm a oa hP _ _ _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hP with rfl | rfl <;> exact .root (by decide),
    fun _ op h => nomatch h⟩

/-- **The other thread's write of `g`, a step of theirs at the callee's
frame `hf2` and policy `[(Q₃, hf)]`**: the writer holds the third
reference to `g`, so the callee's two leave the write's count bound. -/
theorem stepD : OtherStepP A [(Q₃, hf)] Q₃ P₃ hf2 c p (σc.callee a₀) τ₃ := by
  have hv : σc.g.V.heap 0x100 = some g₃ := rfl
  refine ⟨.write (x := 0x100) (o := g₃) (b := g₁.2) hv .ref
      (fun h => by cases h) (fun h => h.resolve_left (by decide)) (.inr (.inr swapOKD)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => ?_) writes₃ (fun _ => by decide) rfl rfl (.inr (by decide)) rfl rfl
      (fun _ _ h => by cases h),
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h | h <;> exact h.elim), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show c y ≤ heldOf hl₃ y
    rw [c_eq, held₃_eq]; (repeat' split) <;> omega
  · rw [c_eq] at hy
    by_cases e : y = 0x80
    · subst e; exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
    · simp [e] at hy
  · show c q + 0 + (hf q + (if q = 0x100 then 1 else 0)) ≤ heldOf hl₃ q
    rw [c_eq, hf_eq, held₃_eq]; (repeat' split) <;> omega
  · show c q + 0 + (hf q + (if q = 0x100 then 1 else 0)) + 0 + 0 + 0 ≤ heldOf hl₃ q
    rw [c_eq, hf_eq, held₃_eq]; (repeat' split) <;> omega
  · rcases hx with hx | hx
    · obtain rfl := changed₃ hx
      exact .inr (.inl (.root (.inl (by decide))))
    · rw [p_eq] at hx; exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x100
    · subst e
      cases hx
      by_cases ey : y = 0x80
      · subst ey; exact .inr (.inl (.root (.inl (by decide))))
      · simp [σc, V₃, l₃, g₃, g₁, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm ey] at hy
    · rw [heap₃_ne e] at hx; rw [hx] at hy
      simp at hy
  · obtain rfl := changed₃ hx
    cases ho; exact absurd hrc (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · rw [heap₃_ne e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- **Resumed and nested at the caller's distinct frame**
(`GRun.nestInPlaceP`): the callee's frame holds two references to `g`,
the caller's frame one; the run of the caller's frame `hf` and policy
`[]` from `σc` ends with the caller holding its reference to `g` again,
and relates `g`, of `Q₀ ∩ P`, by a `SharedRun false` at the caller's
frame to a changed body. -/
example : σc.calleeHf hf a₀ 0x100 = 2 ∧ hf 0x100 = 1 ∧
    ∃ t, GRun (OwnStepM A [] Q₀g Q₃ hf) (OtherStepP A [] Q₃ P₃ hf) (fun _ => 0) (fun _ => 0) σc t ∧
      t.mine 0x100 = 1 ∧ DisciplineP Q₃ P₃ hf t ∧
      ∃ o o', σc.g.V.heap 0x100 = some o ∧ t.g.V.heap 0x100 = some o' ∧ o'.2 ≠ o.2 ∧
        SharedRun false (hf 0x100) o o' := by
  have hstep : OtherStepP A [(Q₃, hf)] Q₃ P₃ (σc.calleeHf hf a₀) c p (σc.callee a₀) τ₃ := by
    rw [hfc]; exact stepD
  have hrun : GRun (OwnStepM A [(Q₃, hf)] Q₀g Q₃ (σc.calleeHf hf a₀))
      (OtherStepP A [(Q₃, hf)] Q₃ P₃ (σc.calleeHf hf a₀)) (fun _ => 0) (fun _ => 0)
      (σc.callee a₀) τ₃ :=
    .env hstep (.done _)
  obtain ⟨hr, hd', -, -, h8⟩ :=
    GRun.nestInPlaceP discC (fun _ => Nat.zero_le _) (GState.callIdle_nil rfl) hQ₀g hMg hrun
  obtain ⟨o, o', ho, ho', hs⟩ := h8 0x100 (.inr rfl) rfl
  refine ⟨by rw [hfc]; decide, by decide, _, hr, by decide, hd', o, o', ho, ho', ?_, hs⟩
  rw [show τ₃.g.V.heap 0x100 = some (g₃.1, g₁.2) from rfl] at ho'; cases ho'
  rw [show σc.g.V.heap 0x100 = some g₃ from rfl] at ho; cases ho
  decide

/-- **With `g` lent instead, at the distinct frames** (`LiftP.Q₀`: `g`
of `Q \ Q₀`, a reference to it in the caller's frame, `hf 0x100 = 1`,
the callee's frame holding two): the nested run relates `g` by a
`LentRun` at the caller's frame count to the changed body. -/
example : hf 0x100 = 1 ∧ ∃ o o', σc.g.V.heap 0x100 = some o ∧ τ₃.g.V.heap 0x100 = some o' ∧
    o' = (g₃.1, g₁.2) ∧ o'.2 ≠ o.2 ∧ LentRun (hf 0x100) o o' := by
  have hstep : OtherStepP A [(Q₃, hf)] Q₃ P₃ (σc.calleeHf hf a₀) c p (σc.callee a₀) τ₃ := by
    rw [hfc]; exact stepD
  have hrun : GRun (OwnStepM A [(Q₃, hf)] LiftP.Q₀ Q₃ (σc.calleeHf hf a₀))
      (OtherStepP A [(Q₃, hf)] Q₃ P₃ (σc.calleeHf hf a₀)) (fun _ => 0) (fun _ => 0)
      (σc.callee a₀) τ₃ :=
    .env hstep (.done _)
  obtain ⟨-, -, -, h6, -⟩ :=
    GRun.nestInPlaceP discC (fun _ => Nat.zero_le _) (GState.callIdle_nil rfl) LiftP.hQ₀ LiftP.hM hrun
  obtain ⟨o, o', ho, ho', hr⟩ := h6 0x100 (.inr rfl) (by decide)
  have e' := ho'
  rw [show τ₃.g.V.heap 0x100 = some (g₃.1, g₁.2) from rfl] at e'; cases e'
  have e := ho
  rw [show σc.g.V.heap 0x100 = some g₃ from rfl] at e; cases e
  exact ⟨by decide, g₃, _, ho, ho', rfl, by decide, hr⟩

/-! #### An own step at `P`: the call's drop of `g`

`ILiftsAtP.codeRunIdle` at the write permission `P₃ = {g}`, on a code of
one argument, `g` (`0x100`, of `Q₃` and in `P₃`), which it drops
(`lean_dec_ref`), returning a scalar: its one own step is a real
operation. Two entries, each witnessing one side of the statement; no
one entry witnesses both, since a get window opens only on a shared
object (`PendStep.getOpen`) and the part of the drop's domain that
depends on `Q₀` sees only positive counts:

- `σw`: `σc`, read here as the callee's entry (holding the argument's
  reference to `g`), after another thread opened a get window on `g`
  (`PendStep.getOpen`, a step of theirs at `P₃`, `otherW`): of the
  discipline at `P₃` (`discW`) and of none at `⊥` for `Q₃`
  (`not_discW`), the window being open on `g ∈ Q₃`, so only the theorem
  at `P₃` applies. The heap is multi-threaded, so the drop is in its
  domain at every `Q₀` (`stepOK₆`): the run is given with `g` lent
  (`LiftP.Q₀`) and with `g` protected (`Q₀g`, `g ∈ Q₀ ∩ P₃`).
- `σS`, `g` single-threaded at count 2 (the caller's frame's reference
  and the call's): the drop touches it at a positive count, so the
  drop's domain holds at `LiftP.Q₀` (`g` lent) and fails at `Q₀g` (`g`
  protected): the contract holds at the first and fails at the second
  (`not_liftsS`). -/

/-- A code of one argument, `g`, which it drops, at the view `V` and
bytes `rd`, to the call state `t`, returning a scalar; it claims no
sequential execution. -/
def dropSpec (V : AllocView) (rd : ByteReader) (t : CallState) : CodeSpec where
  Pre _ _ _ := True
  Exec _ _ _ _ _ := False
  ExecI args V₀ rd₀ io
    | .ok (r, V', rd') => args = [0x100] ∧ r = LeanObjectModel.box 0 ∧ V₀ = V ∧ rd₀ = rd ∧
        io = ⟨[.own t], none⟩ ∧ V' = t.view ∧ rd' = t.bytes
    | .abort => False

/-- The call's references after its drop of its one reference to `g`. -/
def heldD : Nat → Nat := fun q => argRefs [0x100] q - if q = 0x100 then 1 else 0

theorem heldD_eq (q : Nat) : heldD q = resultRefs (LeanObjectModel.box 0) q := by
  show argRefs [0x100] q - (if q = 0x100 then 1 else 0) = resultRefs (LeanObjectModel.box 0) q
  rw [show resultRefs (LeanObjectModel.box 0) q = 0 by simp [resultRefs, box_isScalar]]
  by_cases h : q = 0x100
  · subst h; decide
  · simp only [argRefs, h, ite_false, Nat.sub_zero]
    split
    · rfl
    · exact List.count_eq_zero.mpr (by simpa using h)

theorem mc_eq : mc = argRefs [0x100] := funext fun q => by
  show (if q = 0x100 then 1 else 0) = argRefs [0x100] q
  by_cases h : q = 0x100
  · subst h; decide
  · simp only [argRefs, h, ite_false]
    split
    · rfl
    · exact (List.count_eq_zero.mpr (by simpa using h)).symm

theorem dropLegalI (E : RuntimeEnv A) {V : AllocView} {rd : ByteReader} {t : CallState}
    (hs : CallStep E (fun _ => False) (CallState.entry [0x100] V rd) t) (hh : t.held = heldD)
    (hraw : t.raw = []) (hresv : t.resv = []) : (dropSpec V rd t).LegalI E [0x100] V rd := by
  refine ⟨fun _ _ h => h.elim, fun io out hx => ?_⟩
  rcases out with ⟨r, V', rd'⟩ | _
  · obtain ⟨-, rfl, -, -, rfl, rfl, rfl⟩ := hx
    refine ⟨⟨by decide, rfl, t, .own hs (.nil _), rfl, rfl, hh.trans (funext heldD_eq), hraw, hresv⟩,
      ?_⟩
    simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request, CallState.grant,
      hraw, CallState.entry]
  · exact hx.elim

/-- **The drop's contract among other threads at `P₃`**, from `κ`: its
one execution's own step in its domain at `Q₀`, and at the lifted end,
idle. -/
theorem dropLifts (E : RuntimeEnv A) {Q₀ : Nat → Prop} {κ : RunState} {V : AllocView}
    {rd : ByteReader} {t : CallState}
    (hs : CallStep E (fun _ => False) (CallState.entry [0x100] V rd) t) (hh : t.held = heldD)
    (hraw : t.raw = []) (hresv : t.resv = [])
    (hok : LiftStepOK Q₀ hf (fun _ => False) κ (CallState.entry [0x100] V rd) t)
    (hmk : κ.g.marks = []) :
    ILiftsAtP A [] Q₀ Q₃ P₃ hf E κ (dropSpec V rd t) [0x100] V rd (fun _ _ => True) := by
  intro _ _ _ hidle _ _ _ _ _
  refine ⟨dropLegalI E hs hh hraw hresv, fun io g V₂ rd₂ hex => ?_⟩
  obtain ⟨-, rfl, -, -, rfl, rfl, rfl⟩ := hex
  exact ⟨hidle, hok, fun _ _ _ _ _ => ⟨GState.callIdle_nil hmk, trivial⟩⟩

/-! ##### Under another thread's open window on `g` -/

/-- `g`, its slot taken by the window: the scalar it held saved. -/
def g₅ : Obj := (g₃.1, .sealed .ref 16 [0])

def l₅ : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, g₅)]

/-- Another thread's get window open on `g`, the reference it lends from
parked. -/
def w₅ : GState :=
  { σc.g with
    V := { V₃ with heap := V₃.heap.set 0x100 g₅ }
    rd := readerOf l₅
    pend := [.refGet 0x100 1 .open (.parked 0x100)] }

/-- The callee's entry, `σc`'s state with the window open: the call
holds the argument's reference to `g`. -/
def σw : RunState := ⟨w₅, mc, fun _ => False, fun _ => False, none⟩

def V₅ : AllocView := ⟨.ofList l₅, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

theorem w₅_V : w₅.V = V₅ := by
  show { V₃ with heap := V₃.heap.set 0x100 g₅ } = V₅
  have : V₃.heap.set 0x100 g₅ = LeanHeap.ofList l₅ := by
    funext x
    by_cases e : x = 0x100
    · subst e; rfl
    · by_cases e1 : x = 0x40
      · subst e1; rfl
      · by_cases e2 : x = 0x80
        · subst e2; rfl
        · simp [V₃, l₃, l₅, LeanHeap.set, LeanHeap.ofList, List.lookup, e,
            beq_false_of_ne e, beq_false_of_ne e1, beq_false_of_ne e2]
  rw [this]; rfl

theorem V₅_heap {x : Nat} {o : Obj} (h : V₅.heap x = some o) :
    (x = 0x40 ∧ o = box (-1)) ∨ (x = 0x80 ∧ o = box (-1)) ∨ (x = 0x100 ∧ o = g₅) := by
  simp only [V₅, l₅, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem wf₅ : V₅.WF A (readerOf l₅) := by
  have hok : HeapListOK A l₅ := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₅, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₅_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem laidW : σw.Laid A hf := by
  apply RunState.Laid.of_laid
  show w₅.V.Laid A (readerOf l₅)
  rw [w₅_V]; exact wf₅.laid

/-- The opening writes only `g`'s storage. -/
theorem writes₅ : WritesOnly (readerOf l₃) (readerOf l₅) 0x100 g₃.extent := fun x hx => by
  have e1 : g₃.encode.length = 16 := by decide
  have e2 : g₅.encode.length = 16 := by decide
  have e3 : g₃.extent = 16 := rfl
  show readerOf l₅ x = readerOf l₃ x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, l₃, l₅, List.find?, h]
  · have h1 : ¬ x < 256 + g₃.encode.length := by omega
    have h2 : ¬ x < 256 + g₅.encode.length := by omega
    simp [readerOf, l₃, l₅, List.find?, h1, h2]

theorem heap₅_ne {x : Nat} (e : x ≠ 0x100) : σw.g.V.heap x = σc.g.V.heap x := by
  show (if x = 0x100 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h e

theorem changed₅ {x : Nat} (hx : σc.g.Changed w₅ x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := w₅) laid₃.1 (a := 0x100) rfl (Nat.le_refl _) writes₅ hx
    with h | h
  · exact Classical.byContradiction fun e => h (heap₅_ne e)
  · exact h

theorem pendHeld₅_eq (q : Nat) : w₅.pendHeld q = if q = 0x100 then 1 else 0 := by
  simp [w₅, GState.pendHeld, PendingOp.parked, Lender.parkedAt, IsScalar]

/-- The opening of the window on `g` from `σc`, with encoded bytes. -/
theorem open₅ :
    PendStep A (fun _ => 0) (fun q => if q = 1 ∧ ¬ IsScalar 1 then 1 else 0) σc.g w₅ := by
  refine PendStep.getOpen (x := 0x100) (w := 1) (h := g₃.1) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writes₅ (fun _ => by decide)
  funext q; simp [w₅, σc, IsScalar]

/-- **The opening is another thread's step at `P₃`** (`EnvStepP.pending`):
it changes `g` alone, of `Q₃ ∩ P₃`, which the opener holds a reference
to beyond the call's and its caller's. -/
theorem otherW : OtherStepP A [] Q₃ P₃ hf (fun _ => 0)
    (fun q => if q = 1 ∧ ¬ IsScalar 1 then 1 else 0) σc σw := by
  have hsc : IsScalar 1 := by decide
  refine ⟨.pending open₅ (fun x _ _ _ hne hq => by
    rcases hq with rfl | rfl
    · exact absurd (by simp [σw, w₅, σc]) hne
    · rfl), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σc, GState.writers]), rfl, .inr (.inl open₅),
    fun _ h => absurd h (by simp [σc]), fun op h => by
      have hz : ∀ l : List PendingOp, (∀ o ∈ l, o.callLent = false) → l.count op = 0 :=
        fun l hl => List.count_eq_zero.mpr fun hm => by rw [hl _ hm] at h; cases h
      rw [hz _ (by simp [σw, w₅, PendingOp.callLent]), hz _ (by simp [σc, PendingOp.callLent])]⟩
  · show 0 + (if q = 0x100 then 1 else 0) + hf q ≤ heldOf hl₃ q
    rw [hf_eq, held₃_eq]; (repeat' split) <;> omega
  · rw [GState.markHeld_nil rfl]
    have h : 0 + (if q = 0x100 then 1 else 0) + hf q + 0 + w₅.pendHeld q + 0 ≤ heldOf hl₃ q := by
      rw [hf_eq, held₃_eq, pendHeld₅_eq]; (repeat' split) <;> omega
    exact Nat.le_trans h (Nat.le_add_right _ _)
  · rcases hx with hx | hx
    · obtain rfl := changed₅ hx
      exact .inr (.inl (.root (.inl (by decide))))
    · simp [hsc] at hx
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [g₅, ObjBody.refs, ObjBody.fields] at hy
    · rw [heap₅_ne e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl := changed₅ hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [g₅, ObjBody.refs, ObjBody.fields] at hlt
    · rw [heap₅_ne e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- With the window open, a state of the discipline at `P₃`. -/
theorem discW : DisciplineP Q₃ P₃ hf σw := (otherW.discipline discC).2.1

/-- At `P = ⊥` no discipline protects `g` with the window open. -/
theorem not_discW : ¬ Discipline Q₃ hf σw := fun hd =>
  hd.winNotQ 0x100 1 .open (.parked 0x100) (List.mem_singleton_self _) (.inr rfl)

theorem htW : σw.g.TokensOK := by
  refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
  simp [σw, w₅, σc, V₃] at hb

/-- After the call's drop of `g` under the window: its count `-2`. -/
def V₆ : AllocView := { w₅.V with heap := w₅.V.heap.setRc 0x100 (-2) }

def rd₆ : ByteReader := writeBytes (readerOf l₅) 0x100 (rcBytes (-2))

def t₆ : CallState := ⟨V₆, rd₆, heldD, [], []⟩

theorem dec₆ : DecRef 0x100 w₅.V (readerOf l₅) (.ok (V₆, rd₆)) := by
  refine ⟨g₅, rfl, ?_⟩
  rw [show decRef g₅.1.rc = some (-2) by decide]
  simp only
  split
  next h => exact absurd h (by decide)
  exact ⟨g₅, rfl, rfl,
    fun x hx => writeBytes_writesOnly (readerOf l₅) 0x100 (rcBytes (-2)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem taskFree₅ : TaskFree w₅.V.heap 0x100 := fun c _ o ho _ size fs h => by
  rw [w₅_V] at ho
  rcases V₅_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    simp [LeanObjectModelTests.RelySteps.box, g₅, g₃] at h

/-- `lean_dec_ref(g)` under the window, the call's own step. -/
theorem step₆ (E : RuntimeEnv A) :
    CallStep E (fun _ => False) (CallState.entry [0x100] w₅.V (readerOf l₅)) t₆ :=
  .drop (by decide) taskFree₅ dec₆

/-- **The drop under the window is in its domain at every `Q₀`**: the
heap is multi-threaded, every object at a nonpositive count, so the
drop touches none at a positive count and no object has a count of `1`;
what the drop can exhaust is allocator-backed and packable. -/
theorem stepOK₆ {Q₀ : Nat → Prop} :
    LiftStepOK Q₀ hf (fun _ => False) σw (CallState.entry [0x100] w₅.V (readerOf l₅)) t₆ := by
  refine ⟨fun a n _ _ _ => ⟨fun _ h => h.elim, fun _ o ho => ?_⟩,
    fun a _ _ _ => ⟨fun c _ o ho => ?_, fun x o _ ho hrc => ?_⟩,
    fun a o o' _ ho hrc _ _ _ => ?_, fun a o _ ho hrc _ _ => ?_⟩
  all_goals (simp only [CallState.entry] at ho; rw [w₅_V] at ho)
  · rcases V₅_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  · rw [show (CallState.entry [0x100] w₅.V (readerOf l₅)).view = V₅ from w₅_V]
    rcases V₅_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨⟨16, by decide⟩, fun _ => by unfold Packable; decide⟩
  all_goals rcases V₅_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd hrc (by decide)

/-- **`ILiftsAtP.codeRunIdle` at `P₃`, from an entry no discipline at
`⊥` admits for `Q₃`**: `σw`, with another thread's window open on `g`,
is of the discipline at `P₃` and of none at `⊥` for `Q₃`; from it the code's drop of `g`
(the call's one reference, `1` to `0`: the other threads' steps keep
the call's references, so the run takes the own step) gives a run of
the caller's frame `hf` at `P₃`, each own step between idle states,
ending idle at the drop's view, `g`'s count `-2`. -/
example (E : RuntimeEnv A) : ¬ Discipline Q₃ hf σw ∧ DisciplineP Q₃ P₃ hf σw ∧
    σw.mine 0x100 = 1 ∧ ∃ c p t,
    GRun (fun c p u u' => OwnStepM A [] LiftP.Q₀ Q₃ hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
      (OtherStepP A [] Q₃ P₃ hf) c p σw t ∧
    t.g.V = V₆ ∧ t.g.V.heap 0x100 ≠ σw.g.V.heap 0x100 ∧ t.mine 0x100 = 0 ∧ t.g.CallIdle := by
  obtain ⟨c, p, t, hr, hV, -, hmine, -, hidle, -⟩ :=
    ILiftsAtP.codeRunIdle LiftP.hQ₀ LiftP.hM (dropLifts E (step₆ E) rfl rfl rfl stepOK₆ rfl) discW
      laidW htW (GState.callIdle_nil rfl) rfl rfl mc_eq (fun _ h => h) trivial ⟨[.own t₆], none⟩
      (LeanObjectModel.box 0) V₆ rd₆ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (tr := [t₆]) rfl
  refine ⟨not_discW, discW, by decide, c, p, t, hr, hV, by rw [hV]; decide, ?_, hidle⟩
  rw [hmine]; simp [resultRefs, box_isScalar]

/-- **The same with `g` protected** (`Q₀g`, `g ∈ Q₀ ∩ P₃`): the drop is
in its domain there too (`stepOK₆`), and the run's own steps are at
`Q₀g`. -/
example (E : RuntimeEnv A) : ∃ c p t,
    GRun (fun c p u u' => OwnStepM A [] Q₀g Q₃ hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
      (OtherStepP A [] Q₃ P₃ hf) c p σw t ∧
    t.g.V = V₆ ∧ t.mine 0x100 = 0 ∧ t.g.CallIdle := by
  obtain ⟨c, p, t, hr, hV, -, hmine, -, hidle, -⟩ :=
    ILiftsAtP.codeRunIdle hQ₀g hMg (dropLifts E (step₆ E) rfl rfl rfl stepOK₆ rfl) discW
      laidW htW (GState.callIdle_nil rfl) rfl rfl mc_eq (fun _ h => h) trivial ⟨[.own t₆], none⟩
      (LeanObjectModel.box 0) V₆ rd₆ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (tr := [t₆]) rfl
  refine ⟨c, p, t, hr, hV, ?_, hidle⟩
  rw [hmine]; simp [resultRefs, box_isScalar]

/-! ##### `g` single-threaded: the drop's domain decided by `Q₀` -/

/-- `g` single-threaded at count 2: the caller's frame's reference and
the call's. -/
def gS : Obj := (⟨2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

def lS : List (Nat × Obj) := [(0x40, box (-1)), (0x100, gS)]

def hlS : List (Nat × Nat) := [(0x40, 1), (0x100, 2)]

def VS : AllocView := ⟨.ofList lS, [], [(0x40, 16), (0x100, 16)]⟩

/-- The callee's entry: the call holds the argument's reference to `g`,
the caller's frame `hf` the other. -/
def σS : RunState :=
  ⟨⟨VS, readerOf lS, heldOf hlS, [], [], [], [], [], [], []⟩, mc,
      fun _ => False, fun _ => False, none⟩

theorem heldS_eq (y : Nat) : heldOf hlS y = (if y = 0x40 then 1 else 0) + if y = 0x100 then 2 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x100
    · subst h2; decide
    · simp [heldOf, hlS, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem VS_heap {x : Nat} {o : Obj} (h : VS.heap x = some o) :
    (x = 0x40 ∧ o = box (-1)) ∨ (x = 0x100 ∧ o = gS) := by
  simp only [VS, lS, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem wfS : VS.WF A (readerOf lS) := by
  have hok : HeapListOK A lS := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [VS, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases VS_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem not_reachS {roots : Nat → Prop} (hr : ¬ roots 0x100) :
    ¬ OwnedReach VS.heap [] (fun _ => True) roots 0x100 := by
  have key : ∀ p ∈ lS, p.2.2.refs.count 0x100 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem discS : Discipline Q₃ hf σS where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lS) (hl := hlS) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show (if q = 0x100 then 1 else 0) + hf q ≤ heldOf hlS q
    rw [hf_eq, heldS_eq]; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show (if q = 0x100 then 1 else 0) + hf q ≤ heldOf hlS q
    rw [hf_eq, heldS_eq]; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lS
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl
    · exact .root (by decide)
    · rw [show σS.g.V.heap 0x100 = some gS from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    rcases ha with rfl | rfl
    · cases ho; exact absurd h (by decide)
    · refine ⟨not_reachS ?_, not_reachS ?_⟩
      · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
        · exact absurd h (by decide)
        · rw [show σS.g.V.heap 0x100 = some gS from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
      · intro h; cases h
  staleSource _ _ h := absurd h (by simp [σS])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σS]) fun _ _ => by simp [σS]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem htS : σS.g.TokensOK := by
  refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
  simp [σS, VS] at hb

/-- After the call's drop of `g`: its count `1`. -/
def VS' : AllocView := { VS with heap := VS.heap.setRc 0x100 1 }

def rdS' : ByteReader := writeBytes (readerOf lS) 0x100 (rcBytes 1)

def tS : CallState := ⟨VS', rdS', heldD, [], []⟩

theorem decS : DecRef 0x100 VS (readerOf lS) (.ok (VS', rdS')) := by
  refine ⟨gS, rfl, ?_⟩
  rw [show decRef gS.1.rc = some 1 by decide]
  simp only
  split
  next h => exact absurd h (by decide)
  exact ⟨gS, rfl, rfl,
    fun x hx => writeBytes_writesOnly (readerOf lS) 0x100 (rcBytes 1) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem taskFreeS : TaskFree VS.heap 0x100 := fun c _ o ho _ size fs h => by
  rcases VS_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    simp [LeanObjectModelTests.RelySteps.box, gS] at h

/-- `lean_dec_ref(g)`, `2` to `1`, the call's own step. -/
theorem stepS (E : RuntimeEnv A) :
    CallStep E (fun _ => False) (CallState.entry [0x100] VS (readerOf lS)) tS :=
  .drop (by decide) taskFreeS decS

/-- **The drop is in its domain at `LiftP.Q₀`**, `g` lent: the one
object of `Q₀`, the box, is at a nonpositive count, so the drop touches
none of `Q₀` at a positive count; what it can exhaust is
allocator-backed and packable; no object has a count of `1`. -/
theorem stepOKS :
    LiftStepOK LiftP.Q₀ hf (fun _ => False) σS (CallState.entry [0x100] VS (readerOf lS)) tS := by
  refine ⟨fun a n _ _ _ => ⟨fun _ h => h.elim, fun ha o ho => ?_⟩,
    fun a _ _ _ => ⟨fun c _ o ho => ?_, fun x o hx ho hrc => ?_⟩,
    fun a o o' _ ho hrc _ _ _ => ?_, fun a o _ ho hrc _ _ => ?_⟩
  · subst ha; cases ho; decide
  · rcases VS_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨⟨16, by decide⟩, fun _ => by unfold Packable; decide⟩
  · subst hx; cases ho; exact absurd hrc (by decide)
  all_goals rcases VS_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd hrc (by decide)

/-- **The drop is out of its domain at `Q₀g`**, `g` protected: it
touches `g`, of `Q₀g`, at count 2. -/
theorem not_stepOKS :
    ¬ LiftStepOK Q₀g hf (fun _ => False) σS (CallState.entry [0x100] VS (readerOf lS)) tS :=
  fun h => (h.2.1 0x100 (by decide) decS rfl).2 0x100 gS (.inr rfl) rfl (by decide) (.inl rfl)

/-- **No contract at `Q₀g`**: at `σS` the code's one execution asks its
drop's domain at `Q₀g`, which fails. -/
theorem not_liftsS (E : RuntimeEnv A) :
    ¬ ILiftsAtP A [] Q₀g Q₃ P₃ hf E σS (dropSpec VS (readerOf lS) tS) [0x100] VS (readerOf lS)
      (fun _ _ => True) := fun h => by
  obtain ⟨-, hX⟩ := h (discS.monoP fun _ h => h.elim) (RunState.Laid.of_laid wfS.laid) htS
    (GState.callIdle_nil rfl) rfl rfl mc_eq (fun _ h => h) trivial
  exact not_stepOKS (hX _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).2.1

/-- **`ILiftsAtP.codeRunIdle` at `P₃` with `g` lent and touched**: the
drop's domain holds at `LiftP.Q₀` and fails at `Q₀g`; the contract at
`LiftP.Q₀` gives a run of the caller's frame `hf` at `P₃` from `σS`,
each own step between idle states, ending idle at the drop's view, `g`
single-threaded at count `1`, the call's reference to it spent. -/
example (E : RuntimeEnv A) :
    LiftStepOK LiftP.Q₀ hf (fun _ => False) σS (CallState.entry [0x100] VS (readerOf lS)) tS ∧
    ¬ LiftStepOK Q₀g hf (fun _ => False) σS (CallState.entry [0x100] VS (readerOf lS)) tS ∧
    σS.mine 0x100 = 1 ∧ ∃ c p t,
    GRun (fun c p u u' => OwnStepM A [] LiftP.Q₀ Q₃ hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
      (OtherStepP A [] Q₃ P₃ hf) c p σS t ∧
    t.g.V = VS' ∧ t.g.V.heap 0x100 ≠ σS.g.V.heap 0x100 ∧ t.mine 0x100 = 0 ∧ t.g.CallIdle := by
  obtain ⟨c, p, t, hr, hV, -, hmine, -, hidle, -⟩ :=
    ILiftsAtP.codeRunIdle LiftP.hQ₀ LiftP.hM (dropLifts E (stepS E) rfl rfl rfl stepOKS rfl)
      (discS.monoP fun _ h => h.elim) (RunState.Laid.of_laid wfS.laid) htS (GState.callIdle_nil rfl)
      rfl rfl mc_eq (fun _ h => h) trivial ⟨[.own tS], none⟩ (LeanObjectModel.box 0) VS' rdS'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (tr := [tS]) rfl
  refine ⟨stepOKS, not_stepOKS, by decide, c, p, t, hr, hV, by rw [hV]; decide, ?_, hidle⟩
  rw [hmine]; simp [resultRefs, box_isScalar]

end Frame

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
