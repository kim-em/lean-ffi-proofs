/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.Loan
import LeanObjectModelTests.PendingEdge

/-!
# A loan followed at the caller, through a nested call

Non-vacuity of `TRun.loanOutcome`, `TRun.nestMut` and
`LoanTrace.resume_iff`, on `Loan.lean`'s run: a third thread's step,
then the call's in-place push of the box `Bx` onto the array `X`.

- At the call's own frame (`TRun.loanOutcome`): the array's loan is live
  to the end, its object related by an `InPlaceRun`; the box's ends at
  the push, the call holding no reference to it after it.
- The same run as a callee's: a caller in `Loan.lean`'s entry state
  passes it all its references (`a = s₀.mine`, keeping none), so the
  callee's entry and frame are the caller's (`callee_eq`, `calleeHf_eq`).
  `TRun.nestMut` gives the caller's traced run and both loans along it
  at the caller's frame; with nothing kept, the box's loan ends at the
  caller where it ends at the callee (`LoanTrace.resume_iff`).
- `PendingEdge.lean`'s mixed run (its own step updating a ref the
  frame lends, `Q₀` the box alone within `Q`) as a callee's of a caller
  whose frame is that frame, passing nothing (`GRun.nestInPlace`): at
  the caller, the ref is related by an `InPlaceRun` across the nested
  call, its body changed, and the box by a `Rely` step.
-/

namespace LeanObjectModelTests.LoanNest

open LeanObjectModel LeanObjectModelTests.Loan

private abbrev A : AddrProfile := .aarch64_va48

/-- Each state of the trace: the call holds the array throughout. -/
theorem mem_tr {st : RunStep} (h : st ∈ tr) : st.post = s₁ ∨ st.post = s₂ := by
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem mem_split {pre tail : List RunStep} {st : RunStep} (e : tr = pre ++ st :: tail) :
    st ∈ tr := by rw [e]; exact List.mem_append_right _ List.mem_cons_self

/-- **The array's loan is live to the end** (`TRun.loanOutcome`'s first
case), related by an `InPlaceRun`: a stop would leave the call without
the array's reference, which it holds at every state. -/
theorem array_live : ∃ o', LoanLive hf s₂ 0x100 o' ∧ InPlaceRun 0 (X []) o' := by
  rcases run.loanOutcome (Ψ := []) discipline₀ (fun _ h => h) (fun _ h => h.elim) loan₀ with
    ⟨-, h⟩ | ⟨_, _, st, _, _, u, om, e, -, hown, -, hlu, hr, -, hm, -⟩
  · exact h
  · rcases hm with hm | hm | hp
    · rcases mem_tr (mem_split e) with h | h <;> rw [h] at hm <;> exact absurd hm (by decide)
    · rcases mem_tr (mem_split e) with h | h <;> rw [h] at hm <;>
        exact (GState.not_reserved_nil rfl _ hm).elim
    · exact (hlu.not_published hr (by decide) (hp.published hown.consumed)).elim

/-- **The box's loan ends at the push** (`TRun.loanOutcome`'s second
case): the prefix is the other thread's step, the stop the call's push,
after which the call holds none of the box's references. -/
theorem box_stops : ∃ (pre tail : List RunStep) (st : RunStep), tr = pre ++ st :: tail ∧
    st.own = true ∧ st.post.mine 0x40 = 0 := by
  rcases run.loanOutcome (Ψ := []) discipline₀ (fun _ h => h) (fun _ h => h.elim) loanB₀ with
    ⟨-, o', hl', -⟩ | ⟨pre, tail, st, -, -, u, om, e, -, hown, -, hlu, hip, ho, hm, -⟩
  · exact absurd hl'.2.1 (by decide)
  · have hnp := hlu.not_published hip (by decide)
    refine ⟨pre, tail, st, e, ho, ?_⟩
    rcases hm with hm | hr | hp
    · exact hm
    · rcases mem_tr (mem_split e) with h | h <;> rw [h] at hr <;>
        exact (GState.not_reserved_nil rfl _ hr).elim
    · exact (hnp (hp.published hown.consumed)).elim

/-! ## The run as a callee's -/

/-- The callee's entry when the caller passes all its references is the
caller's state. -/
theorem callee_eq : s₀.callee s₀.mine = s₀ := by
  simp only [RunState.callee, s₀, RunState.mk.injEq, true_and, and_true]
  funext b; simp

/-- and its frame the caller's: the caller keeps nothing. -/
theorem calleeHf_eq : s₀.calleeHf hf s₀.mine = hf := by
  funext q; simp [RunState.calleeHf, hf]

theorem runCallee : TRun (OwnStep A [(Q, hf)] Q (s₀.calleeHf hf s₀.mine))
    (OtherStep A [(Q, hf)] Q (s₀.calleeHf hf s₀.mine)) tr
    (fun q => single 0x40 q + (fun _ => 0) q) (fun q => (fun _ => 0) q + (fun _ => 0) q)
    (s₀.callee s₀.mine) s₂ := by
  rw [callee_eq, calleeHf_eq]; exact run

/-- **The loans through the nested call** (`TRun.nestMut`): the caller's
traced run, and the box's loan (passed to the callee) followed at both
frames. -/
theorem nested :
    TRun (OwnStep A [] Q hf) (OtherStep A [] Q hf) (tr.map (RunStep.resume s₀ s₀.mine))
        (fun q => single 0x40 q + (fun _ => 0) q) (fun q => (fun _ => 0) q + (fun _ => 0) q) s₀
        (s₀.resume s₀.mine s₂) ∧
      LoanTrace hf 0x40 Bx (tr.map (RunStep.resume s₀ s₀.mine)) ∧
      LoanTrace (s₀.calleeHf hf s₀.mine) 0x40 Bx tr := by
  obtain ⟨hrun, hl⟩ := TRun.nestMut discipline₀ (fun _ => Nat.le_refl _) (GState.callIdle_nil rfl)
    (fun _ h => h) (fun _ h => h.elim) runCallee
  exact ⟨hrun, (hl _ _ loanB₀).1, (hl _ _ loanB₀).2 (by decide)⟩

/-- **With nothing kept, the caller's loan is the callee's**
(`LoanTrace.resume_iff`): the box's loan along the resumed trace is its
loan along the callee's. -/
example : LoanTrace hf 0x40 Bx (tr.map (RunStep.resume s₀ s₀.mine)) ↔
    LoanTrace (s₀.calleeHf hf s₀.mine) 0x40 Bx tr :=
  LoanTrace.resume_iff (Nat.le_refl _)

/-- The resumed end state is the callee's: the caller kept nothing. -/
example : (s₀.resume s₀.mine s₂).mine 0x40 = 0 := by decide

end LeanObjectModelTests.LoanNest

namespace LeanObjectModelTests.LoanNestInPlace

open LeanObjectModel LeanObjectModelTests.PendingEdge

private abbrev A : AddrProfile := .aarch64_va48

theorem callee_eq : s₀.callee (fun _ => 0) = s₀ := by
  simp only [RunState.callee, s₀, RunState.mk.injEq, true_and, and_true]
  funext b; simp

theorem calleeHf_eq : s₀.calleeHf hf (fun _ => 0) = hf := by
  funext q; simp [RunState.calleeHf, s₀]

theorem runCallee : GRun (OwnStepM A [(Q, hf)] Q₀ Q (s₀.calleeHf hf (fun _ => 0)))
    (OtherStep A [(Q, hf)] Q (s₀.calleeHf hf (fun _ => 0)))
    (fun q => (fun _ => 0) q + (fun _ => 0) q) (fun q => (fun _ => 0) q + (fun _ => 0) q)
    (s₀.callee (fun _ => 0)) s₂ := by
  rw [callee_eq, calleeHf_eq]; exact run

/-- **What the caller lends, across the nested call**
(`GRun.nestInPlace`, its `hM` met by the frame's reference to the ref):
the ref related by a `LentRun` at the frame's reference, its body
changed, and the box by a `Rely` step. -/
example : Rely Q₀ hf s₀.g.V.heap s₂.g.V.heap ∧
    ∃ o o', s₀.g.V.heap 0x200 = some o ∧ s₂.g.V.heap 0x200 = some o' ∧
      LentRun (hf 0x200) o o' ∧ o ≠ o' := by
  obtain ⟨-, hr, hin⟩ := GRun.nestInPlace discipline₀ (fun _ => Nat.le_refl _) (GState.callIdle_nil rfl)
    (fun _ h => .inl h)
    (fun a hq hq₀ => by
      rcases hq with rfl | rfl
      · exact absurd rfl hq₀
      · decide) runCallee
  obtain ⟨o, o', ho, ho', hrun⟩ := hin 0x200 (.inr rfl) (by decide)
  cases ho; cases ho'
  exact ⟨hr, _, _, rfl, rfl, hrun, by simp [S]⟩

end LeanObjectModelTests.LoanNestInPlace
