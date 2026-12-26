/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.EnvStepP
import LeanObjectModelTests.MarkEvent

/-!
# The observation lift at a run index `P` (SC-2P)

Non-vacuity of `IRun.iLiftsP` and `IRun.runMutP` at `P ≠ ⊥`, on
`RelySteps.RefSwapRetained`'s heap laid out by its encoding (`MarkEvent`'s
`SwapLift`): the multi-threaded ref `g` (`0x100`), lent to the call
(`Q \ Q₀`, beside the box `0x40` its own steps protect) and in the run
index `P`, which another thread exchanges during the call
(`EnvStepP.NonVacuousRef`'s `Ref.set` of `g`, a `SharedWrite`). The run
`[env]` of that change lifts through the generic lift at `P`, and its
lifted run relates `g` by a `LentRun` to its changed slot: the other
thread's write of the shared ref is, as a change of the object, an
`InPlaceStep` (`SharedWrite.inPlaceStep`, `SharedRun.lentRun`), though
the call, holding no reference to `v`, could not make it itself. With `g` instead among the objects the call's own
steps protect (`Q₀g`, `Q₀ ∩ P`), the lifted run relates it by a
`SharedRun` to a body no `Rely` step reaches, the other threads' write
admitted. At `P = ⊥` the change is no other threads' step, so no lifted
run takes it (`IEnvSteps` fails).

`SwapThenWrite` is the row-48 case itself, the run `[refSwap g, env]`:
the code exchanges the lent `g` (`RefSwapOK` at the full `Q`), then
another thread writes it from the lifted state; `IRun.runMutP` relates
`g` by a `LentRun` to a word neither the entry's nor the code's, and at
`P = ⊥` no lifted run takes the other thread's change.
-/

namespace LeanObjectModelTests.LiftP

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps.RefSwapRetained (g₀ l hl hf V₀ hf_eq held_eq heap_ne reach_v)
open LeanObjectModelTests.RelySteps.RefSet (g₁ c c_eq p p_eq)
open LeanObjectModelTests.EnvStepP.NonVacuousRef (Q₃ P₃ swapOK₃)
open LeanObjectModelTests.MarkEvent.SwapLift (wf writes)

private abbrev l₁ : List (Nat × Obj) := LeanObjectModelTests.MarkEvent.SwapLift.l₁

private abbrev A : AddrProfile := .aarch64_va48

/-- The call's own steps protect the box; `g` is lent. -/
abbrev Q₀ : Nat → Prop := (· = 0x40)

/-- The run's first state: `RefSwapRetained`'s, its bytes the heap's encoding. -/
def σ : RunState := ⟨⟨V₀, readerOf l, heldOf hl, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

/-- After the other thread's `Ref.set g v`: `g` holds `v` (`0x80`), its
bytes re-encoded. -/
def σ' : RunState :=
  ⟨⟨{ V₀ with heap := V₀.heap.set 0x100 (g₀.1, g₁.2) }, readerOf l₁,
    fun y => heldOf hl y + p y - c y, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

/-- The call state at `σ`: no reference of the call's, no token. -/
def cs : CallState := ⟨V₀, readerOf l, fun _ => 0, [], []⟩

theorem disc₀ : Discipline Q₃ hf σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by rcases ha with rfl | rfl <;> exact .root (by decide)
  owned a o ha ho h := by rcases ha with rfl | rfl <;> cases ho <;> exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ]) fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem disc : DisciplineP Q₃ P₃ hf σ := disc₀.monoP fun _ h => h.elim

theorem laid : σ.Laid A hf := RunState.Laid.of_laid wf.laid

theorem heap_ne' {x : Nat} (e : x ≠ 0x100) : σ'.g.V.heap x = σ.g.V.heap x := by
  show (if x = 0x100 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h e

/-- What the exchange changes is `g`: its heap entry, or a byte of its storage. -/
theorem changed {x : Nat} (hx : σ.g.Changed σ'.g x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := σ'.g) laid.1 (a := 0x100) rfl (Nat.le_refl _) writes hx with h | h
  · exact Classical.byContradiction fun e => h (heap_ne' e)
  · exact h

/-- **The other thread's `Ref.set g v`, at the run index `P`** (an
`OtherStepP`): `NonVacuousRef.step₃` with the bytes re-encoded. -/
theorem step : OtherStepP A [] Q₃ P₃ hf c p σ σ' := by
  have hv : σ.g.V.heap 0x100 = some g₀ := rfl
  refine ⟨.write (x := 0x100) (o := g₀) (b := g₁.2) hv .ref
      (fun h => by cases h) (fun h => h.resolve_left (by decide)) (.inr (.inr swapOK₃)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => ?_) writes (fun _ => by decide) rfl rfl (.inr (by decide)) rfl rfl
      (fun _ _ h => by cases h),
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show c y ≤ heldOf hl y
    rw [c_eq, held_eq]; (repeat' split) <;> omega
  · rw [c_eq] at hy
    by_cases e : y = 0x80
    · subst e; exact ⟨LeanObjectModelTests.RelySteps.box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
    · simp [e] at hy
  · show c q + 0 + hf q ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; (repeat' split) <;> omega
  · show c q + 0 + hf q + 0 + 0 + 0 ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; (repeat' split) <;> omega
  · rcases hx with hx | hx
    · obtain rfl := changed hx
      exact .inr (.inl (.root (.inl (by decide))))
    · rw [p_eq] at hx; exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x100
    · subst e
      cases hx
      by_cases ey : y = 0x80
      · subst ey; exact .inr (.inl (.root (.inl (by decide))))
      · simp [σ, V₀, l, g₀, g₁, LeanHeap.ofList, List.lookup, ObjBody.refs, ObjBody.fields,
          IsScalar, Ne.symm ey] at hy
    · rw [heap_ne' e] at hx; rw [hx] at hy
      simp at hy
  · obtain rfl := changed hx
    cases ho; exact absurd hrc (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · rw [heap_ne' e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- At `P = ⊥` the exchange is no other threads' step: the frame would keep
`g`'s body. -/
theorem not_step {c' p' : Nat → Nat} {τ : RunState} (h : OtherStep A [] Q₃ hf c' p' σ τ)
    (hV : τ.g.V = σ'.g.V) : False := by
  have := ((h.frame disc₀).1 0x100 g₀ (g₀.1, g₁.2) (.inr rfl) rfl
    (by rw [hV]; rfl)).1
  exact absurd (congrArg Prod.snd this) (by decide)

theorem ht : σ.g.TokensOK := by
  refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
  simp [σ, V₀] at hb

theorem hA : σ.At cs :=
  ⟨rfl, rfl, rfl, fun _ => by simp [σ, cs], (fun _ h => nomatch h), (fun _ h => nomatch h),
    List.nodup_nil⟩

theorem hQ₀ : ∀ a, Q₀ a → Q₃ a := fun _ h => .inl h

theorem hM : ∀ a, Q₃ a → ¬ Q₀ a → 0 < hf a := fun a ha h0 => by
  rcases ha with rfl | rfl
  · exact absurd rfl h0
  · decide

/-- The contract's run: the other threads' change, `g` exchanged. -/
theorem irun {E : RuntimeEnv A} {G : Nat → Prop} :
    IRun E G cs [.env σ'.g.V σ'.g.rd] (cs.withView σ'.g.V σ'.g.rd) :=
  .env (.nil _)

/-- **The generic lift at `P`** (`IRun.iLiftsP`): the run meets `ILiftsP`
at the run index, from the restart asking nothing past the change. -/
example {E : RuntimeEnv A} {G : Nat → Prop} :
    ILiftsP A [] Q₀ Q₃ P₃ hf G (fun _ _ => True) σ cs [.env σ'.g.V σ'.g.rd] :=
  irun.iLiftsP (E := E) hQ₀ hA disc laid ht (fun _ => GState.callIdle_nil rfl)
    (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => nomatch h)
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), trivial⟩)

/-- **The other thread's write of the lent ref is, as a change of the
object, a `LentRun`** (`SharedRun.lentRun`): `g`'s `SharedWrite` from
`g₀` to the ref holding `v`, a `SharedRun` of a lent object, is a
`LentRun`. The relation is of the object alone: the call, holding no
reference to `v` (`cs`), could not make the exchange itself. -/
example : LentRun (hf 0x100) g₀ (g₀.1, g₁.2) :=
  SharedRun.lentRun (.step (o₁ := (g₀.1, g₁.2)) (.inr ⟨rfl, .ref, by decide⟩) (.refl _))

/-- **The lifted run relates the lent ref by a `LentRun` to its changed
slot** (`IRun.runMutP`): along the other thread's exchange
(`IEnvStepsP`), the run lifts at `P`, and `g`, lent (`Q \ Q₀`) and in
`P`, is related by a `LentRun` from `g₀` to the ref holding `v`, whose
body differs. -/
example {E : RuntimeEnv A} {G : Nat → Prop} : ∃ o o', σ.g.V.heap 0x100 = some o ∧
    o' = (g₀.1, g₁.2) ∧ o'.2 ≠ o.2 ∧ LentRun (hf 0x100) o o' := by
  obtain ⟨c', p', τ, -, hτ, -, -, -, h6, -⟩ := irun.runMutP (E := E) (G := G) (Fin := fun _ _ => True)
    hQ₀ hM hA disc laid ht (fun _ => GState.callIdle_nil rfl)
    (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => nomatch h)
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), trivial⟩)
    ⟨c, p, σ', step, rfl, rfl, fun _ _ _ => trivial⟩
  obtain ⟨o, o', ho, ho', hr⟩ := h6 0x100 (.inr rfl) (by decide)
  have e : τ.g.V.heap 0x100 = some (g₀.1, g₁.2) := by rw [hτ.view]; rfl
  rw [e] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨g₀, _, rfl, rfl, by decide, hr⟩

/-! ### `g` among the objects the call's own steps protect

With `g` in `Q₀g` as well as in `P₃` (`Q₀ ∩ P`), the other thread's
write of it is no `Rely` step (a `Rely` step keeps the body), and the
lifted run relates it by a `SharedRun` of a protected object
(`SharedRun false`), which admits the write. -/

/-- The call's own steps protect the box and `g`. -/
abbrev Q₀g : Nat → Prop := fun a => a = 0x40 ∨ a = 0x100

theorem hQ₀g : ∀ a, Q₀g a → Q₃ a := fun _ h => h

theorem hMg : ∀ a, Q₃ a → ¬ Q₀g a → 0 < hf a := fun _ ha h0 => absurd ha h0

/-- **The lifted run relates a protected ref of `P` by a `SharedRun` to a
body no `Rely` step reaches** (`IRun.runMutP`): along the other thread's
exchange, the run lifts at `P`, and `g`, of `Q₀ ∩ P`, is related by a
`SharedRun false` from `g₀` to the ref holding `v`, whose body differs. -/
example {E : RuntimeEnv A} {G : Nat → Prop} : ∃ o o', σ.g.V.heap 0x100 = some o ∧
    o' = (g₀.1, g₁.2) ∧ o'.2 ≠ o.2 ∧ SharedRun false (hf 0x100) o o' := by
  obtain ⟨c', p', τ, -, hτ, -, -, -, -, h8⟩ := irun.runMutP (E := E) (G := G) (Fin := fun _ _ => True)
    hQ₀g hMg hA disc laid ht (fun _ => GState.callIdle_nil rfl)
    (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => nomatch h)
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), trivial⟩)
    ⟨c, p, σ', step, rfl, rfl, fun _ _ _ => trivial⟩
  obtain ⟨o, o', ho, ho', hr⟩ := h8 0x100 (.inr rfl) rfl
  have e : τ.g.V.heap 0x100 = some (g₀.1, g₁.2) := by rw [hτ.view]; rfl
  rw [e] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨g₀, _, rfl, rfl, by decide, hr⟩

/-- **The frame at the lifted run taken** (`ILiftTraceP.frameMut`): the
lifted run of the change through `step` ends at `σ'`, where `g`, of
`Q₀ ∩ P`, is related by a `SharedRun false` from `g₀` to a changed body. -/
example {E : RuntimeEnv A} {G : Nat → Prop} : ∃ o, σ'.g.V.heap 0x100 = some o ∧
    o.2 ≠ g₀.2 ∧ SharedRun false (hf 0x100) g₀ o := by
  have hI : ILiftsP A [] Q₀g Q₃ P₃ hf G (fun _ _ => True) σ cs [.env σ'.g.V σ'.g.rd] :=
    irun.iLiftsP (E := E) hQ₀g hA disc laid ht (fun _ => GState.callIdle_nil rfl)
      (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => nomatch h)
      (fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), trivial⟩)
  have htr : ILiftTraceP A [] Q₀g Q₃ P₃ hf σ cs [.env σ'.g.V σ'.g.rd] σ' :=
    .env step rfl rfl (.nil _ _)
  obtain ⟨-, -, -, -, -, -, h8⟩ := ILiftTraceP.frameMut (E := E) hQ₀g hMg irun hI htr hA disc laid ht
  obtain ⟨o, o', ho, ho', hr⟩ := h8 0x100 (.inr rfl) rfl
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨o', ho', by rw [show σ'.g.V.heap 0x100 = some (g₀.1, g₁.2) from rfl] at ho'; cases ho'; decide, hr⟩

/-- **At `P = ⊥` no lifted run takes the change**: `IEnvSteps` asks an
`OtherStep` at `⊥` to the change's view, which would keep `g`'s body. -/
example : ¬ IEnvSteps A [] Q₀ Q₃ hf σ cs [.env σ'.g.V σ'.g.rd] := fun ⟨_, _, _, h, hV, _, _⟩ =>
  not_step h hV

/-! ## The code exchanges the lent ref, then another thread writes it

TRUST.md's row-48 case itself: the run `[refSwap g, env]` from
`MarkEvent.SwapLift`'s state, `g` lent (`Q₃ \ Q₀`) and in `P₃`. The code's
own `Ref.set g v` (its contract's exchange, `RefSwapOK` at the full `Q₃`)
is lifted to the call's own exchange; then another thread's `Ref.set g 3`
(a `SharedWrite` of `g`, at the full `Q₃` too) is an `OtherStepP` from the
lifted state. `IRun.runMutP` relates `g` by a `LentRun`
to the other thread's ref, holding neither the entry's word nor the
code's; at `P = ⊥` no lifted run takes the other thread's change. -/

namespace SwapThenWrite

open LeanObjectModelTests.MarkEvent.SwapLift (t effect)

abbrev cs : CallState := LeanObjectModelTests.MarkEvent.SwapLift.cs

/-- `SwapLift`'s state: the call holds `v` (`0x80`). -/
abbrev σ : RunState := LeanObjectModelTests.MarkEvent.SwapLift.σ

theorem disc₀ : Discipline Q₃ hf σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show LeanObjectModelTests.MarkEvent.SwapLift.mine₀ q + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; unfold LeanObjectModelTests.MarkEvent.SwapLift.mine₀; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show LeanObjectModelTests.MarkEvent.SwapLift.mine₀ q + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; unfold LeanObjectModelTests.MarkEvent.SwapLift.mine₀; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by rcases ha with rfl | rfl <;> exact .root (by decide)
  owned a o ha ho h := by rcases ha with rfl | rfl <;> cases ho <;> exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σ, LeanObjectModelTests.MarkEvent.SwapLift.σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ, LeanObjectModelTests.MarkEvent.SwapLift.σ])
    fun _ _ => by simp [σ, LeanObjectModelTests.MarkEvent.SwapLift.σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem disc : DisciplineP Q₃ P₃ hf σ := disc₀.monoP fun _ h => h.elim

theorem laid : σ.Laid A hf := RunState.Laid.of_laid wf.laid

theorem ht : σ.g.TokensOK := by
  refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
  simp [σ, LeanObjectModelTests.MarkEvent.SwapLift.σ, V₀] at hb

theorem hA : σ.At cs :=
  ⟨rfl, rfl, rfl, fun _ => by simp [σ, LeanObjectModelTests.MarkEvent.SwapLift.σ, cs,
    LeanObjectModelTests.MarkEvent.SwapLift.cs], (fun _ h => nomatch h), (fun _ h => nomatch h),
    List.nodup_nil⟩

/-- What `v` reaches is itself. -/
theorem reach_v' {z : Nat} (h : OwnedReach σ.g.V.heap σ.g.L (fun _ => True) (· = 0x80) z) :
    z = 0x80 := by
  induction h with
  | root h => exact h
  | edge _ ho hlt _ ih =>
    subst ih; cases ho
    simp [LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt

/-- The code's exchange keeps the caller's retention at the full `Q₃`. -/
theorem swapOK₁ : RefSwapOK [] Q₃ hf c σ.g 0x100 g₀ g₁.2 :=
  ⟨⟨16, [1], rfl⟩, by decide,
    fun y z hy hz => by
      rw [c_eq] at hy
      by_cases e : y = 0x80
      · subst e; obtain rfl := reach_v' hz
        exact ⟨LeanObjectModelTests.RelySteps.box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
      · simp [e] at hy,
    fun P R hm a oa hP _ _ _ => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
      rcases hP with rfl | rfl <;> exact .root (by decide),
    fun _ op h => nomatch h⟩

/-- The state the code's exchange is lifted to. -/
abbrev σ₁ : RunState := σ.liftIn [] t σ.g.raw σ.g.resv

/-- The other thread's stored word: the scalar `3`. -/
def b₃ : ObjBody := .sealed .ref 16 [3]

/-- `g` holding `3`, encoded. -/
def l₂ : List (Nat × Obj) := [(0x40, LeanObjectModelTests.RelySteps.box (-1)),
  (0x80, LeanObjectModelTests.RelySteps.box (-1)), (0x100, (g₀.1, b₃))]

/-- What the other thread's exchange takes out of `g`: the code's `v`. -/
def p₂ : Nat → Nat := fun y => g₁.2.refs.count y

/-- After the other thread's `Ref.set g 3`. -/
def σ₂ : RunState :=
  ⟨⟨{ σ₁.g.V with heap := σ₁.g.V.heap.set 0x100 (g₀.1, b₃) }, readerOf l₂,
    fun y => σ₁.g.held y + p₂ y - 0, σ₁.g.L, σ₁.g.D, σ₁.g.dels, σ₁.g.raw, σ₁.g.resv, σ₁.g.marks,
    σ₁.g.pend⟩, σ₁.mine, σ₁.mineTok, σ₁.hfTok, σ₁.callWin⟩

theorem mine₁_eq (q : Nat) : σ₁.mine q = 0 := by
  show LeanObjectModelTests.MarkEvent.SwapLift.mine₀ q + g₀.2.refs.count q -
    (ObjBody.sealed .ref 16 [0x80]).refs.count q = 0
  unfold LeanObjectModelTests.MarkEvent.SwapLift.mine₀
  have e0 : g₀.2.refs.count q = 0 := by simp [g₀, ObjBody.refs, IsScalar]
  rw [e0, show ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] by decide]
  by_cases h : q = 0x80
  · subst h; decide
  · simp [h, Ne.symm h]

theorem held₁_eq (q : Nat) : σ₁.g.held q =
    (if q = 0x40 then 1 else 0) + if q = 0x100 then 2 else 0 := by
  show heldOf hl q - LeanObjectModelTests.MarkEvent.SwapLift.mine₀ q + σ₁.mine q = _
  rw [mine₁_eq, held_eq]; unfold LeanObjectModelTests.MarkEvent.SwapLift.mine₀
  (repeat' split) <;> omega

theorem heap₁ : σ₁.g.V.heap 0x100 = some (g₀.1, g₁.2) := rfl

theorem heap₂_ne {x : Nat} (e : x ≠ 0x100) : σ₂.g.V.heap x = σ₁.g.V.heap x := by
  show (if x = 0x100 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h e

theorem heap₁_ne {x : Nat} (e : x ≠ 0x100) : σ₁.g.V.heap x = σ.g.V.heap x := by
  show (if x = 0x100 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h e

/-- The lifted state's bytes encode its heap. -/
theorem wf₁ : σ₁.g.V.WF A σ₁.g.rd := by
  have hok : HeapListOK A l₁ := by decide
  have hh : V₀.heap.set 0x100 (g₀.1, g₁.2) = LeanHeap.ofList l₁ := by
    funext a
    by_cases h1 : a = 0x100
    · subst h1; rfl
    · simp only [LeanHeap.set, h1, ↓reduceIte]
      by_cases h2 : a = 0x40
      · subst h2; rfl
      · by_cases h3 : a = 0x80
        · subst h3; rfl
        · simp [V₀, l, l₁, LeanObjectModelTests.MarkEvent.SwapLift.l₁, LeanHeap.ofList, List.lookup,
            beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]
  have e : σ₁.g.V = ⟨.ofList l₁, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩ := by
    show ({ V₀ with heap := V₀.heap.set 0x100 (g₀.1, g₁.2) } : AllocView) = _
    rw [hh]; rfl
  rw [e]
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    have hm := mem_of_lookup hc
    simp only [l₁, LeanObjectModelTests.MarkEvent.SwapLift.l₁, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact absurd rfl hne | decide

theorem laid₁ : σ₁.Laid A hf := RunState.Laid.of_laid wf₁.laid

theorem writes₂ : WritesOnly (readerOf l₁) (readerOf l₂) 0x100 (Obj.extent (g₀.1, g₁.2)) :=
    fun x hx => by
  have e1 : (Obj.encode (g₀.1, g₁.2)).length = 16 := by decide
  have e2 : (Obj.encode (g₀.1, b₃)).length = 16 := by decide
  have e3 : Obj.extent (g₀.1, g₁.2) = 16 := rfl
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, l₁, LeanObjectModelTests.MarkEvent.SwapLift.l₁, l₂, List.find?, h]
  · have h1 : ¬ x < 256 + (Obj.encode (g₀.1, g₁.2)).length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (g₀.1, b₃)).length := by omega
    simp [readerOf, l₁, LeanObjectModelTests.MarkEvent.SwapLift.l₁, l₂, List.find?, h1, h2]

/-- What the other thread's exchange changes is `g`. -/
theorem changed₂ {x : Nat} (hx : σ₁.g.Changed σ₂.g x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := σ₂.g) laid₁.1 (a := 0x100) heap₁ (Nat.le_refl _) writes₂ hx
    with h | h
  · exact Classical.byContradiction fun e => h (heap₂_ne e)
  · exact h

/-- The other thread's exchange keeps the retention at the full `Q₃`. -/
theorem swapOK₂ : RefSwapOK [] Q₃ hf (fun _ => 0) σ₁.g 0x100 (g₀.1, g₁.2) b₃ :=
  ⟨⟨16, [0x80], rfl⟩, by decide,
    fun _ _ hy _ => absurd hy (Nat.lt_irrefl 0),
    fun P R hm a oa hP _ _ _ => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
      rcases hP with rfl | rfl <;> exact .root (by decide),
    fun _ op h => nomatch h⟩

/-- **The other thread's `Ref.set g 3` from the lifted state, at `P₃`**. -/
theorem step₂ : OtherStepP A [] Q₃ P₃ hf (fun _ => 0) p₂ σ₁ σ₂ := by
  refine ⟨.write (x := 0x100) (o := (g₀.1, g₁.2)) (b := b₃) heap₁ .ref
      (fun h => by cases h) (fun h => h.resolve_left (by decide)) (.inr (.inr swapOK₂)) rfl
      (fun y => by simp [b₃, ObjBody.refs, IsScalar]) (fun _ => rfl) (fun y => Nat.zero_le _) rfl
      (fun y => rfl) rfl rfl rfl
      (fun _ y hy => absurd hy (Nat.lt_irrefl 0)) writes₂ (fun _ => by decide) rfl rfl
      (.inr (by decide)) rfl rfl (fun _ _ h => by cases h),
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + σ₁.mine q + hf q ≤ σ₁.g.held q
    rw [mine₁_eq, hf_eq, held₁_eq]; (repeat' split) <;> omega
  · show 0 + σ₁.mine q + hf q + 0 + 0 + 0 ≤ σ₁.g.held q + min (p₂ q) (0 - 0)
    rw [mine₁_eq, hf_eq, held₁_eq, Nat.sub_self, Nat.min_zero]; (repeat' split) <;> omega
  · rcases hx with hx | hx
    · obtain rfl := changed₂ hx
      exact .inr (.inl (.root (.inl (by decide))))
    · -- the reference taken out is `v`, reached through `g`'s old slot
      have e : x = 0x80 := by
        simp only [p₂] at hx
        rw [show g₁.2.refs = [0x80] by decide] at hx
        simp only [List.count_singleton] at hx
        split at hx <;> first | omega | (rename_i h; exact (beq_iff_eq.mp h).symm)
      subst e
      exact .inr (.inl (.edge (y := 0x100) (.root (.inl (by decide))) heap₁ (by decide) trivial))
  · by_cases e : x = 0x100
    · subst e; cases hx
      simp [b₃, ObjBody.refs, ObjBody.fields, IsScalar] at hy
    · rw [heap₂_ne e] at hx; rw [hx] at hy; simp at hy
  · obtain rfl := changed₂ hx
    rw [heap₁] at ho; cases ho; exact absurd hrc (by decide)
  · by_cases e : x = 0x100
    · subst e; rw [heap₁] at ho; cases ho; exact absurd hu (by decide)
    · rw [heap₂_ne e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- The run: the code's exchange, then the other thread's. -/
theorem irun {E : RuntimeEnv A} :
    IRun E (· = 0x100) cs [.refSwap .swap 0x100 t, .env σ₂.g.V σ₂.g.rd] (t.withView σ₂.g.V σ₂.g.rd) :=
  .refSwap effect (.env (.nil _))

/-- What the generic lift asks at the exchange and after it: `g` outside
`Q₀`, the global `g` held by the caller's frame, `RefSwapOK` at `Q₃`; then
nothing past the other thread's change. -/
theorem restarts : IRestartsP A [] Q₀ Q₃ P₃ hf (· = 0x100) (fun _ _ => True) σ cs
    [.refSwap .swap 0x100 t, .env σ₂.g.V σ₂.g.rd] :=
  ⟨by decide, fun g hg => .inl (by subst hg; decide), fun o b ho hb => by
      have : o = g₀ := by
        have : σ.g.V.heap 0x100 = some g₀ := rfl
        rw [this] at ho; cases ho; rfl
      subst this
      have : b = g₁.2 := by simp [t, LeanObjectModelTests.MarkEvent.SwapLift.t, LeanHeap.set] at hb; exact hb.symm
      subst this
      exact ⟨fun _ => ⟨swapOK₁, fun e => nomatch e⟩, fun h => absurd h (by decide)⟩,
    fun _ _ _ _ => ⟨(fun _ _ h => nomatch h),
      fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), trivial⟩⟩⟩

/-- **The row-48 case lifted** (`IRun.runMutP`): the code exchanges the lent
`g` and another thread then writes it; the run lifts at `P₃`, and `g` is
related by a `LentRun` from the entry's `g₀` to the other thread's ref,
whose word is neither the entry's nor the code's: the call's own
exchange and the other thread's write, each an `InPlaceStep` of the
object. -/
example {E : RuntimeEnv A} : ∃ o o', σ.g.V.heap 0x100 = some o ∧ o' = (g₀.1, b₃) ∧
    o'.2 ≠ o.2 ∧ o'.2 ≠ g₁.2 ∧ LentRun (hf 0x100) o o' := by
  obtain ⟨-, -, τ, -, hτ, -, -, -, h6, -⟩ := irun.runMutP (E := E) (Ψ := []) hQ₀ hM hA disc laid ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => by simp at h)
    restarts (fun _ _ _ => ⟨fun _ => 0, p₂, σ₂, step₂, rfl, rfl, fun _ _ _ => trivial⟩)
  obtain ⟨o, o', ho, ho', hr⟩ := h6 0x100 (.inr rfl) (by decide)
  have e : τ.g.V.heap 0x100 = some (g₀.1, b₃) := by rw [hτ.view]; rfl
  rw [e] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨g₀, _, rfl, rfl, by decide, by decide, hr⟩

/-- The lifted state is one of the discipline at `⊥`: the code's exchange
as the call's own step (`RefSwapEffect.ownStep`), whose run keeps it. -/
theorem disc₁ : Discipline Q₃ hf σ₁ := by
  obtain ⟨o, b, hst⟩ := effect.ownStep (Q₀ := Q₀) (Ψ := []) hA disc₀ laid (GState.callIdle_nil rfl)
    (by decide) List.not_mem_nil (fun _ => rfl) (.root (.inl (by decide))) fun o b ho hb => by
      have : o = g₀ := by
        have : σ.g.V.heap 0x100 = some g₀ := rfl
        rw [this] at ho; cases ho; rfl
      subst this
      have : b = g₁.2 := by simp [t, LeanObjectModelTests.MarkEvent.SwapLift.t, LeanHeap.set] at hb; exact hb.symm
      subst this
      exact swapOK₁
  have hr : GRun (OwnStepM A [] Q₀ Q₃ hf) (OtherStep A [] Q₃ hf) _ _ σ σ₁ := .own (.refx hst) (.done _)
  exact (hr.callMut disc₀ hQ₀ hM).1

/-- **At `P = ⊥` no lifted run takes the other thread's change**: the
lifted exchange's state is of the discipline at `⊥`, laid out, with
well-formed tokens, and any `OtherStep` at `⊥` from it would keep `g`'s
body, which the change replaces. -/
example : ¬ IEnvSteps A [] Q₀ Q₃ hf σ cs [.refSwap .swap 0x100 t, .env σ₂.g.V σ₂.g.rd] := fun h => by
  have ht₁ : σ₁.g.TokensOK := by
    refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
    simp [σ₁, RunState.liftIn, t, LeanObjectModelTests.MarkEvent.SwapLift.t, V₀] at hb
  obtain ⟨_, _, τ, hs, hV, _, _⟩ := h disc₁ laid₁ ht₁
  have hs' : OtherStep A [] Q₃ hf _ _ σ₁ τ := hs
  have := ((hs'.frame disc₁).1 0x100 (g₀.1, g₁.2) (g₀.1, b₃) (.inr rfl) heap₁
    (by rw [hV]; rfl)).1
  exact absurd (congrArg Prod.snd this) (by decide)

end SwapThenWrite

/-! ## The redefined dot names, used at `P = ⊥`

The `P`-namespace names that were `type_of%` aliases of their `⊥` forms
(`DisciplineP.callReads_at`, `ILiftsP.run`, `MarkSegmentP.grun`,
`OtherStepP.busy`, ...) now name the theorems at a general `P`. A use of
one at `⊥`, by its full name on hypotheses of the `⊥` abbreviations or by
dot notation on a hypothesis of the unfolded type, still elaborates, at
its `⊥` statement. -/

section BotUses

variable {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q G : Nat → Prop} {hf : Nat → Nat}

/-- `DisciplineP.callReads_at` on a `Discipline` hypothesis. -/
example {κ : RunState} {L K : List InFlight} {s : CallState} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧
      g ∉ κ.g.D) :
    CallReads G (fun q => κ.g.held q - κ.mine q) L κ.g.D s :=
  DisciplineP.callReads_at hd hL hV hheld hroots

/-- The same by dot notation, on a hypothesis of the unfolded type. -/
example {κ : RunState} {L K : List InFlight} {s : CallState}
    (hd : DisciplineP Q (fun _ => False) hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧
      g ∉ κ.g.D) :
    CallReads G (fun q => κ.g.held q - κ.mine q) L κ.g.D s :=
  hd.callReads_at hL hV hheld hroots

/-- `ILiftsP.run` on `ILifts`, `IEnvSteps` and `Discipline` hypotheses,
at its `⊥` conclusion (`OtherStep`). -/
example {E : RuntimeEnv A} {Fin : RunState → CallState → Prop} (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) {σ : RunState} (hI : ILifts A Ψ Q₀ Q hf G Fin σ s evs)
    (hE : IEnvSteps A Ψ Q₀ Q hf σ s evs) (hA : σ.At s) (hd : Discipline Q hf σ)
    (hl : σ.Laid A hf) (ht : σ.g.TokensOK) :
    ∃ c p τ, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ τ ∧ τ.At u ∧ Fin τ u :=
  ILiftsP.run hQ₀ hM h hI hE hA hd hl ht

/-- `MarkSegmentP.grun` on a `MarkSegment` hypothesis, and by dot
notation on the unfolded type. -/
example {w : Nat} {reqs : List Nat} {σ τ : RunState} (h : MarkSegment A Ψ Q₀ Q hf w reqs σ τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ τ :=
  MarkSegmentP.grun h

example {w : Nat} {reqs : List Nat} {σ τ : RunState}
    (h : MarkSegmentP A Ψ Q₀ Q (fun _ => False) hf w reqs σ τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ τ :=
  h.grun

/-- `OtherStepP.busy` on an `OtherStep` hypothesis, and by dot notation
on the unfolded type. -/
example {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hb : ¬ s.g.CallIdle) : ¬ s'.g.CallIdle :=
  OtherStepP.busy h hb

example {c p : Nat → Nat} {s s' : RunState} (h : OtherStepP A Ψ Q (fun _ => False) hf c p s s')
    (hb : ¬ s.g.CallIdle) : ¬ s'.g.CallIdle :=
  h.busy hb

end BotUses

end LeanObjectModelTests.LiftP
