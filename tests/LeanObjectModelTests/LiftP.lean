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
lifted run relates `g` by a `SharedRun` of a lent object to its changed
slot; at `P = ⊥` the change is no other threads' step, so no lifted run
takes it (`IEnvSteps` fails).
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
    fun _ => False, fun _ => False⟩

/-- After the other thread's `Ref.set g v`: `g` holds `v` (`0x80`), its
bytes re-encoded. -/
def σ' : RunState :=
  ⟨⟨{ V₀ with heap := V₀.heap.set 0x100 (g₀.1, g₁.2) }, readerOf l₁,
    fun y => heldOf hl y + p y - c y, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False⟩

/-- The call state at `σ`: no reference of the call's, no token. -/
def cs : CallState := ⟨V₀, readerOf l, fun _ => 0, [], []⟩

theorem disc₀ : Discipline Q₃ hf σ where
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
    GState.PendKept.of_nil rfl⟩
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

/-- **The lifted run relates the lent ref by a `SharedRun` to its changed
slot** (`IRun.runMutP`): along the other thread's exchange
(`IEnvStepsP`), the run lifts at `P`, and `g`, lent (`Q \ Q₀`) and in
`P`, is related by a `SharedRun` of a lent object from `g₀` to the ref
holding `v`, whose body differs. -/
example {E : RuntimeEnv A} {G : Nat → Prop} : ∃ o o', σ.g.V.heap 0x100 = some o ∧
    o' = (g₀.1, g₁.2) ∧ o'.2 ≠ o.2 ∧ SharedRun true (hf 0x100) o o' := by
  obtain ⟨c', p', τ, -, hτ, -, -, -, -, h7, -⟩ := irun.runMutP (E := E) (G := G) (Fin := fun _ _ => True)
    hQ₀ hM hA disc laid ht (fun _ => GState.callIdle_nil rfl)
    (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => nomatch h)
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), trivial⟩)
    ⟨c, p, σ', step, rfl, rfl, fun _ _ _ => trivial⟩
  obtain ⟨o, o', ho, ho', hr⟩ := h7 0x100 (.inr rfl) (by decide) rfl
  have e : τ.g.V.heap 0x100 = some (g₀.1, g₁.2) := by rw [hτ.view]; rfl
  rw [e] at ho'; cases ho'
  rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho; cases ho
  exact ⟨g₀, _, rfl, rfl, by decide, hr⟩

/-- **At `P = ⊥` no lifted run takes the change**: `IEnvSteps` asks an
`OtherStep` at `⊥` to the change's view, which would keep `g`'s body. -/
example : ¬ IEnvSteps A [] Q₀ Q₃ hf σ cs [.env σ'.g.V σ'.g.rd] := fun ⟨_, _, _, h, hV, _, _⟩ =>
  not_step h hV

end LeanObjectModelTests.LiftP
