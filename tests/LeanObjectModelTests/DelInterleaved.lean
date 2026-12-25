/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnDelSeq

/-!
# Tests for `DelInterleaved`

- **The record's invariant at the starts a run takes** (`recordJ_full`):
  `OwnDelSeq`'s run from entry (`seqFull`: no deletion in progress, the
  call holding `Y`), the call's test of `Y` (`OwnRel.check`), another
  thread's start and free of `X` at the release phase (`OtherStepT`), the
  call's split start at `Y`, its free, then the other threads' edits
  during the deletion. `SeqRD.recordJ_at` gives `RecordJ` at its end from
  the global invariant and the deletions' shape at the one split start the
  run takes, the cut after the other thread's free (`inv₃`, `shape₃`),
  which differs from the cut after the test; at every other own edge no
  `OwnDelStart` leaves, its pre-state having no release of the call's in
  flight (`hstartFull`).
- **What the deletion frees** (`task_not_delKind`, `external_not_delKind`):
  a completed task and an external object are no `DelKind` body, so no
  `start`, `finalST`, `finalMT` or `free` deletes one; a constructor is.
-/

namespace LeanObjectModelTests.DelInterleaved

open LeanObjectModel
open LeanObjectModelTests.OwnDelSeq
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check)
open LeanObjectModelTests.RelySteps (box)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The record's invariant along `OwnDelSeq`'s run from entry -/

/-- `X` freed: `Y`, `Z` and `W`. -/
theorem heap₁ : V₁.heap = LeanHeap.ofList [(0x40, box (-1)), (0x80, box 1), (0x100, box 0)] := by
  funext c
  by_cases e1 : c = 0x400
  · subst e1; rfl
  have b1 : (c == 0x400) = false := beq_false_of_ne e1
  simp [V₁, V₀, AllocView.freeObj, LeanHeap.erase, lS, LeanHeap.ofList, List.lookup, e1, b1]

theorem held₂_eq : held₂ = heldOf [(0x40, 1), (0x80, 1), (0x100, 1)] := by
  funext q
  simp only [held₂, held₀, heldOf, List.lookup, single]
  by_cases h1 : q = 0x400
  · subst h1; decide
  by_cases h2 : q = 0x40
  · subst h2; decide
  by_cases h3 : q = 0x80
  · subst h3; decide
  by_cases h4 : q = 0x100
  · subst h4; decide
  have b1 : (q == 0x400) = false := beq_false_of_ne h1
  have b2 : (q == 0x40) = false := beq_false_of_ne h2
  have b3 : (q == 0x80) = false := beq_false_of_ne h3
  have b4 : (q == 0x100) = false := beq_false_of_ne h4
  simp [b1, b2, b3, b4, h1]

/-- The counts balance at the cut after `X`'s free. -/
theorem inv₃ (rd : ByteReader) : (σ₃ rd).g.Inv := by
  refine ⟨?_, fun a h => by cases h⟩
  show GlobalCount V₁.heap held₂ [] []
  rw [heap₁, held₂_eq]
  exact globalCount_of_check (by decide)

/-- The deletions' shape there: one empty run, nothing being deleted. -/
theorem shape₃ (rd : ByteReader) : (σ₃ rd).g.DelShape where
  perm := by simp [σ₃, e, DelRun.nodes]
  active r hr a k ha := by
    simp only [σ₃, List.mem_singleton] at hr; subst hr; cases ha
  queued r hr t ht := by
    simp only [σ₃, List.mem_singleton] at hr; subst hr; cases ht
  kind a h := by simp [σ₃] at h
  packed r hr t ht := by
    simp only [σ₃, List.mem_singleton] at hr; subst hr; cases ht

/-- `seqFull`'s trace. -/
def trFull (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₁ rd⟩, ⟨false, single 0x400, fun _ => 0, σ₂ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, σ₃ rd⟩] ++
  [⟨true, single 0x40, fun _ => 0, σ₄ rd⟩, ⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, σ₆ rd⟩,
    ⟨false, fun _ => 0, fun q => if q = 0x100 then 1 else 0, σ₇ rd⟩,
    ⟨false, single 0x80, fun _ => 0, σ₈ rd⟩, ⟨false, fun _ => 0, fun _ => 0, σ₉ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, σ₁₀ rd⟩]

/-- **`SeqRD.recordJ_at`'s premise along the run**: the one split start
the run takes leaves the cut after `X`'s free, where the invariant and the
shape hold; from the entry and from every cut after the start no
`OwnDelStart` leaves (no release of the call's in flight); the other two
edges before the start are the other thread's. -/
theorem hstartFull (rd : ByteReader) :
    ∀ (pre post : List RunStep) (a : Nat) (c p : Nat → Nat) (u₁ : RunState),
      trFull rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnDelStart A tid a c p (RunStep.last (σ₀ rd) pre) u₁ →
      (RunStep.last (σ₀ rd) pre).g.Inv ∧ (RunStep.last (σ₀ rd) pre).g.DelShape := by
  intro pre post a c p u₁ e hs
  have hrec : PendingOp.release tid a ∈ (RunStep.last (σ₀ rd) pre).g.pend := by
    cases hs with | start h => exact h
  rcases pre with _ | ⟨st₁, _ | ⟨st₂, _ | ⟨st₃, pre⟩⟩⟩
  · simp [RunStep.last, σ₀] at hrec
  · simp [trFull] at e
  · simp [trFull] at e
  · simp only [trFull, List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    rcases pre with _ | ⟨st₄, pre⟩
    · exact ⟨inv₃ rd, shape₃ rd⟩
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      change PendingOp.release tid a ∈ (RunStep.last (σ₄ rd) pre).g.pend at hrec
      have hm := RunStep.last_mem_cuts (σ₄ rd) pre (⟨true, c, p, u₁⟩ :: post)
      rw [← e] at hm
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h <;> rw [h] at hrec <;>
        simp [σ₄, σ₅, σ₆, σ₇, σ₈, σ₉, σ₁₀] at hrec

/-- **The record's invariant at the end of the run from entry**
(`SeqRD.recordJ_at`, from `hstartFull`). -/
theorem recordJ_full {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} (rd : ByteReader) (hV : V₀.WF A rd) :
    RecordJ tid (.del 0x40 0) (σ₁₀ rd).g :=
  (seqFull (Ψ := Ψ) (Q₀ := Q₀) (Q := Q) (P := P) rd hV).recordJ_at (fun _ _ e => by cases e)
    (hstartFull rd)

/-- The run's witness exists: a reader encoding the entry's view. -/
example : ∃ rd, V₀.WF A rd := wf₀

/-! ## What the deletion frees: the model restriction -/

/-- A completed task with one value is excluded (DEL-TASK's restriction). -/
theorem task_not_delKind : ¬ DelKind (.sealed .task 24 [0x40]) :=
  DelKind.not_task 24 [0x40]

/-- An external object is excluded (out of scope, PLAN.md). -/
theorem external_not_delKind : ¬ DelKind (.sealed .external 24 []) :=
  DelKind.not_external 24 []

/-- A thunk is a `DelKind` body: the restriction is to the two kinds. -/
theorem thunk_delKind : DelKind (.sealed .thunk 24 [0x40, 0]) :=
  fun _ _ => ⟨by simp, by simp⟩

end LeanObjectModelTests.DelInterleaved
