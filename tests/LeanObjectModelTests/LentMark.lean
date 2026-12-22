/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnApply

/-!
# The call's own marking of a lent object (SC-2)

Non-vacuity of `LentMark` and `LentRun`, and of what the walk's check at
the own steps' `Q₀` admits. On `OwnApply.lean`'s `xs`, the call holding
one of `xX`'s two references and its caller's frame the other (`xhf`), `xX`
lent for in-place updates (`xQ = {0x40}`, `xQ₀ = ∅`):
- the call's own `lean_mark_mt` of `xX`, run alone, is a mark segment
  (`MarkSegment.solo`), whose end has `xX` at `markMtRc 2 = -2`;
- across it the caller sees a `LentRun` (`GRun.callMut`) and no
  `InPlaceRun` (`InPlaceRun.unshared`): the pre-SC-2 conclusion was false
  of this run;
- with `xX` in the own steps' set (`Q₀ = xQ`), the walk has no segment
  (`MarkSplit.start`'s `¬ Q₀`);
- the state after the start, `xX` reserved by the call's record, is a
  state of the discipline at `xQ` (`Discipline.reserved` asks `¬ Q` only
  of the reservations that are not the call's), while no other thread's
  step from `xs` reserves `xX` (its `EnvStep.walk` checks `xQ`).
-/

namespace LeanObjectModelTests.LentMark

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv LeanObjectModelTests.OwnApply

private abbrev A : AddrProfile := .aarch64_va48

theorem xidle : xs.g.CallIdle := GState.callIdle_nil rfl

theorem xu : isUnshared xX.1.rc = true := by decide

theorem xhm : 0 < xs.mine 0x40 + xhf 0x40 := by decide

theorem xM : ∀ a, xQ a → ¬ xQ₀ a → 0 < xhf a := fun x hx _ => by subst hx; decide

/-- `xX`'s `MarkSet` is `xX` alone: it has no field. -/
theorem markSetX : MarkSet isUnshared xs.g.V.heap 0x40 [0x40] := by
  have h := markSet_of_check (P := isUnshared) (H := xs.g.V.heap) (r := 0x40) (fuel := 1) (by decide)
  have e : markClosure isUnshared xs.g.V.heap 1 (markStart isUnshared xs.g.V.heap 0x40) = [0x40] := by
    decide
  rw [e] at h; exact h

theorem preX : MarkMtPre 0x40 xs.g.V := by
  refine ⟨.inr rfl, fun M _ c _ o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := xl) ho
  simp only [xl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1; simp [xX]

/-- `xX` is private at `xs`: the frame's and the call's references are
its only ones (`Discipline.owned`). -/
theorem xowned : ¬ Accessible xhf xs 0x40 ∧ ¬ DelAccess xs 0x40 :=
  xdisc.owned 0x40 xX rfl xs_at xu

/-- The sequential walk of `xX` finishes. -/
theorem xrun : ∃ t, MarkRun isUnshared markMtRc (.start xs.g.V.heap 0x40) t ∧ t.todo = [] := by
  obtain ⟨S, hS, -⟩ := xdisc.inv.1
  exact markRun_terminates_of (P := isUnshared) (f := markMtRc) (fun _ h => isUnshared_markMtRc h) hS
    (.inr rfl) (fun h => absurd h (by decide))
    fun c hc o' ho' b hb => (((MarkReach.callAccessible xdisc xhm hc).child xdisc ho' hb).live_of xdisc).1

/-- **The call's own marking of the lent `xX` is a mark segment**
(`MarkSegment.solo`, its own steps protecting `xQ₀ = ∅`), its end `xs`
with `xX`'s count written to `markMtRc 2 = -2`. -/
theorem segment : ∃ reqs τ, MarkSegment A [] xQ₀ xQ xhf 0x40 reqs xs τ ∧
    τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) := by
  obtain ⟨t, ht, hte⟩ := xrun
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, hW, -⟩ := MarkSegment.solo (A := A) (Ψ := []) (Q₀ := xQ₀) xdisc xlaid xidle
    xs_at xu xhm preX markSetX (fun _ _ h => h) (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact xowned.1 h.accessible)
    (fun x hx h => by rw [hp x hx] at h; exact xowned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  refine ⟨_, _, hS, ?_⟩
  show V.heap 0x40 = _
  rw [hW.1]; decide

/-- **Across the mark, the caller sees a `LentRun`, and no `InPlaceRun`**
(`GRun.callMut` on the segment's run, `MarkSegment.grun`): `xX` ends at a
shared count, which no in-place run from its unshared one reaches
(`InPlaceRun.unshared`). -/
example : ∃ τ o', (∃ c p, GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) c p xs τ) ∧
    τ.g.V.heap 0x40 = some o' ∧ LentRun (xhf 0x40) xX o' ∧ ¬ InPlaceRun (xhf 0x40) xX o' := by
  obtain ⟨reqs, τ, hS, hτ⟩ := segment
  obtain ⟨c, p, hrun⟩ := hS.grun
  obtain ⟨o, o', ho, ho', hlr⟩ :=
    (hrun.callMut xdisc (fun _ h => h.elim) xM).2.2.2.2.2 0x40 rfl fun h => h
  rw [xs_at] at ho; cases ho
  rw [hτ] at ho'; cases ho'
  exact ⟨τ, _, ⟨c, p, hrun⟩, hτ, hlr, fun h => absurd (InPlaceRun.unshared h xu) (by decide)⟩

/-- **With `xX` among the own steps' objects, its marking has no
segment**: the start reserves the root's `MarkSet`, `xX` in it, which
the own walk's check at `Q₀ = xQ` refuses (`MarkSplit.start`). -/
example {reqs : List Nat} {τ : RunState} : ¬ MarkSegment A [] xQ xQ xhf 0x40 reqs xs τ := by
  rintro ⟨-, -, ⟨hf, -⟩ | ⟨_, _, _, _, _, _, s₀, _, hst, hb₀, ⟨r, hr, hbc, hw⟩, -⟩⟩
  · rcases hf with h | ⟨o, ho, hu⟩
    · exact absurd h (by decide)
    · rw [xs_at] at ho; cases ho; exact absurd hu (by decide)
  · obtain ⟨-, -, step⟩ := hst.busy (.inr hb₀)
    cases step with
    | start hw0 hu0 _ hMS _ hall _ _ _ _ _ _ _ _ hmk _ _ =>
      rw [hmk] at hr
      simp only [xs, List.nil_append, List.mem_singleton] at hr
      subst hr
      subst hw
      exact (hall _ (hMS.root _ hw0 hu0)).1 rfl
    | step hi => simp [xs] at hi
    | fail hi => simp [xs] at hi
    | finish hi => simp [xs] at hi

/-- **Mid-walk, a call-reserved lent object**: after the call's own start
of `xX`'s marking (`OwnStepM.markStart_of_private` at `xQ₀`), `xX` of `xQ`
is reserved by the call's record, and the state is one of the discipline
at `xQ` (`OwnStepM.discipline_mut`): `Discipline.reserved` asks `¬ Q`
only of what the call does not reserve. -/
example : Discipline xQ xhf (xs.markStart xhf 0x40 [0x40]) ∧
    (xs.markStart xhf 0x40 [0x40]).g.CallReserved 0x40 ∧ xQ 0x40 := by
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  have hst := OwnStepM.markStart_of_private (A := A) (Ψ := []) (Q₀ := xQ₀) xdisc xlaid xidle xs_at xu
    xhm markSetX preX fun x hx => by
      rw [hp x hx]
      exact ⟨fun h => h, fun h => xowned.1 h.accessible, xowned.2,
        GState.not_reserved_nil rfl _, GState.not_pendReach_nil rfl _⟩
  refine ⟨(hst.discipline_mut (fun _ h => h.elim) xM xdisc).2.1, ⟨xs.markRecord xhf 0x40 [0x40],
    by simp [RunState.markStart], rfl, by simp [RunState.markRecord]⟩, rfl⟩

/-- **No other thread's step from `xs` reserves `xX`**: a reservation
that is not the call's is outside `xQ` at the step's end (its
`Discipline.reserved`, `OtherStep.discipline`), and the step keeps the
call's records, none at `xs` (`OtherStep.callMarks`). -/
example {c p : Nat → Nat} {s' : RunState} (h : OtherStep A [] xQ xhf c p xs s') :
    ¬ s'.g.Reserved 0x40 := fun hr => by
  have hd' := (h.discipline xdisc).2.1
  refine (hd'.reserved 0x40 hr).2.1 (fun hc => ?_) rfl
  obtain ⟨r, hr', -, -⟩ := (GState.callReserved_congr h.callMarks 0x40).mp hc
  simp [xs] at hr'

/-- The call state at `xs`: the call's one reference to `xX`, no token. -/
def xcs : CallState := ⟨xV, xrd, xmine, [], []⟩

theorem xs_at_cs : xs.At xcs :=
  ⟨rfl, rfl, rfl, fun _ => by simp [xs, xcs], fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

/-- **The lift of `[mark xX]` at `Q₀ ≠ Q`** (`IRun.iLifts`): the contract's
mark event, as the segment leaves it (`MarkSegment.iRun`), and
`IRestarts`' mark case give what the lift asks, at the own steps'
`xQ₀ = ∅` and the discipline's `xQ`, `Fin` at every segment's end
leaving the mark's view (`xX` at `-2`); so the call's own marking of a
lent object is a lifted event (`ILifts.run`). -/
example {E : RuntimeEnv A} : ∃ reqs V rd,
    ILifts A [] xQ₀ xQ xhf (fun _ => False)
      (fun τ _ => τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2)) xs xcs [.mark 0x40 reqs V rd] := by
  obtain ⟨reqs, τ, hS, hτ⟩ := segment
  have hI : IRun E (fun _ => False) xcs [.mark 0x40 reqs τ.g.V τ.g.rd] (xcs.withView τ.g.V τ.g.rd) :=
    hS.iRun (fun _ h => h.elim) xM xdisc xlaid (fun _ h => xwf.1.scalar_none h) xs_at_cs
      (.inr (show 0 < xmine 0x40 by decide)) preX (.nil _)
  have hno : ¬ ∃ t, CallEvent.own t ∈ [CallEvent.mark 0x40 reqs τ.g.V τ.g.rd] := fun ⟨t, ht⟩ => by
    simp at ht
  exact ⟨reqs, τ.g.V, τ.g.rd, hI.iLifts (fun _ h => h.elim) xs_at_cs xdisc xlaid xtoks (fun _ => xidle)
    (fun _ _ h => nomatch h) (fun h => absurd h hno)
    fun τ' _ hV _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), by
      show τ'.g.V.heap 0x40 = _; rw [hV]; exact hτ⟩⟩

end LeanObjectModelTests.LentMark
