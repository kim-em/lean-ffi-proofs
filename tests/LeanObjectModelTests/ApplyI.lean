/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallLiftI

/-!
# The interleaved application (`ApplyI.lean`, `ApplyIRun.lean`)

Non-vacuity of `ApplyAuxI`, `ApplyEnvSteps`, `ApplyDomI` and
`ApplyAuxI.nestRun`, on `lean_apply_2(rC, box 0, box 3)` of
`OwnApply.lean` (`rs`: the shared closure `rC` at `-3`, held by the
call, its caller's frame and another thread), its code `relSpecI`
(`CallLiftI.lean`: among other threads, another thread may release its
reference to `rC` during it):

- **an application only the interleaved relation has**
  (`relApplyI`): the other thread's release during the code (`rC` at
  `-2`), then `apply_oversat`'s drop of `rC` after it (`-1`), then the
  scalar result applied to `box 3`; no sequential application of the
  same specs from the same view and bytes ends there (`rel_not_seq`:
  `relSpecI`'s sequential execution changes nothing, so the drop leaves
  `-2`);
- **the same application as one run of the caller's**
  (`relApplyI_run`, from `ApplyAuxI.nestRun`): its domain the
  sequential one (`rDom`, through `ApplyDomI.nil_iff`), its code's
  observation realized by the other thread's step (`relEnv`), ending at
  `rC` at `-1`.
-/

namespace LeanObjectModelTests.ApplyI

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.OwnApply LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLiftI.Release

private abbrev A : AddrProfile := .aarch64_va48

/-- The transcript: no other threads' step at a boundary, the other
thread's release during the code (`[.env rV₁ rrd₁]`), `OverReturn` from
`rC` at `-2` to `-1`, then the scalar round. -/
def relObs : ApplyObsI Unit :=
  .over ⟨[], (), (rV, rrd)⟩ ⟨0x1000, 1, []⟩ ⟨false, rHdr, 24, rrd⟩ [] ⟨[.env rV₁ rrd₁], none⟩ (box 0)
    (rV₁, rrd₁) ⟨[], (), (rV₃, rrd₃)⟩ (.scalar ⟨[], (), (rV₃, rrd₃)⟩ [])

/-- **`lean_apply_2(rC, box 0, box 3)` among other threads, the release
during the code**: `rC` ends at `-1`. -/
theorem relApplyI (E : RuntimeEnv A) :
    ApplyAuxI relSpecIs (ApplyPhaseB E) 3 0x40 [box 0, box 3] (rV, rrd) relObs
      (.ok (box 0, rV₃, rrd₃)) :=
  .over (by decide) rfl (by decide) ⟨(rV, rrd), rfl, rOverCall, rfl⟩
    ⟨relSpecI, by simp [relSpecIs], trivial, rfl, box_isScalar 0, .inr ⟨rfl, rrel⟩⟩
    ⟨(rV₃, rrd₃), rfl, rOverReturn⟩
    (.scalar (box_isScalar 0) ⟨(rV₃, rrd₃), rfl, by simp [DecEach, box_isScalar, ApplyGap.endAt]⟩)

/-- **No sequential application ends there**: `relSpecI`'s sequential
execution leaves the view and bytes as they were, so `apply_oversat`'s
drop of `rC` after it leaves `-2`, not `-1`. -/
theorem rel_not_seq (E : RuntimeEnv A) :
    ¬ ApplyAux relSpecIs E 3 0x40 [box 0, box 3] rV rrd (.ok (box 0, rV₃, rrd₃)) := by
  intro h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x40 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [rV_at] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide] at h
  obtain ⟨spec, hS, n, V₀, rd₀, hoc, -, hrest⟩ := h
  simp only [relSpecIs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨rfl, rfl⟩ : V₀ = rV ∧ rd₀ = rrd := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs] at hoc
    exact ⟨hoc.1.trans (nil_view rV).symm, funext fun x => hoc.2.1 x fun _ _ _ h => absurd rfl h⟩
  rcases hrest with ⟨⟨_, h⟩, -⟩ | ⟨g, V₂, rd₂, V₃, rd₃, ⟨obs, hobs⟩, hret, hrec⟩
  · exact h
  obtain ⟨-, hg, -, rfl, rfl⟩ := hobs
  simp only [List.length_nil, Nat.sub_zero, List.take_succ_cons, List.take_zero, List.nil_append,
    List.cons.injEq, and_true] at hg
  subst hg
  unfold OverReturn at hret
  simp only [Bool.false_eq_true, ↓reduceIte] at hret
  rw [iteF (show rHdr.rc ≠ 1 by decide)] at hret
  obtain ⟨o, ho, hdr⟩ := hret
  rw [rV_at] at ho
  cases ho
  simp only [rC, rHdr, show decRef (-3) = some (-2) by decide,
    show ¬ ((-2 : Int) = -3) by decide, ↓reduceIte] at hdr
  obtain ⟨o', -, rfl, -, -⟩ := hdr
  rw [iteT (box_isScalar 0)] at hrec
  obtain ⟨-, hdec⟩ := hrec
  simp only [List.length_nil, Nat.sub_zero, List.drop_succ_cons, List.drop_zero, DecEach,
    box_isScalar, ↓reduceIte] at hdec
  have := congrArg (fun V : AllocView => V.heap 0x40) hdec.1
  exact absurd this (by decide)

/-- With no other threads' step at the boundaries, the sequential
domain (`rDom`) is the interleaved one. -/
theorem rDomI (E : RuntimeEnv A) :
    ApplyDomI A [] rQ rQ rhf relSpecIs E (fun _ es => es = []) (fun _ _ => True) 3 rs 0x40
      [box 0, box 3] :=
  (ApplyDomI.nil_iff 3 rs 0x40 [box 0, box 3]).mpr (rDom E)

theorem argRefs_box0_zero (q : Nat) : argRefs [box 0] q = 0 := by
  rw [argRefs_box0]; simp [resultRefs, box_isScalar]

/-- **The transcript realized**: no step at the boundaries, and the
code's observation, the other thread's release, a step of theirs at
the code's entry (`relEnv`). -/
theorem relEnvI :
    ApplyEnvSteps A [] rQ rQ rhf (fun _ es => es = []) rs 0x40 [box 0, box 3] relObs := by
  refine ⟨rfl, rs, .nil _, fun _ u hOE hu => ⟨rfl, u, .nil _, fun _ => ?_⟩⟩
  have ha : ∀ q, argRefs [box 0] q ≤ u.mine q := fun q => by rw [argRefs_box0_zero]; omega
  obtain ⟨c, p, σ', hO, hV, hrd, -⟩ := relEnv hOE (hu.1.callee ha hu.2.2.2)
    ((RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hu.2.1)) hu.2.2.1
  exact ⟨σ', .env hO hV hrd (.nil _ _), fun _ => ⟨rfl, _, .nil _, fun _ u₃ _ =>
    ⟨rfl, u₃, .nil _, fun _ u _ => ⟨rfl, u, .nil _, trivial⟩⟩⟩⟩

/-- **The interleaved application as one run of the caller's**
(`ApplyAuxI.nestRun`): from `rs`, to `rC` at `-1`, the call holding what
it held less `rC`'s reference, idle. -/
theorem relApplyI_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x40 :: [box 0, box 3]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p rs u ∧
      u.g.V = rV₃ ∧ u.g.rd = rrd₃ ∧
      (∀ q, u.mine q + argRefs (0x40 :: [box 0, box 3]) q = rs.mine q + resultRefs (box 0) q) ∧
      u.g.CallIdle := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, -⟩ :=
    ApplyAuxI.nestRun (fun _ h => h) (fun _ h h' => absurd h h') (relApplyI E) rs rfl rfl (rDomI E)
      relEnvI rdisc rlaid rtoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hm, hi⟩

/-! ## The same release at a boundary: after the code, before `OverReturn` -/

/-- The boundary policy: no other threads' step but the other thread's
release after the code (`.cleanup`), to `rC` at `-2`. -/
def B₁ : ApplyBoundaryPolicy := fun j es => es = [] ∨ (j = .cleanup ∧ es = [(rV₁, rrd₁)])

theorem gap_nil {j : ApplyBoundary} (hj : j ≠ .cleanup) {s u : RunState} {es : ApplyGap}
    (hB : B₁ j es) (hg : ApplyGapTrace A [] rQ rhf s es u) : u = s := by
  rcases hB with rfl | ⟨rfl, -⟩
  · cases hg; rfl
  · exact absurd rfl hj

/-- The transcript: the code's sequential execution (no event, `rC` at
`-3` when it returns), then the other thread's release (`[(rV₁, rrd₁)]`,
`rC` at `-2`) before `OverReturn`, which drops it to `-1`. -/
def relObs₁ : ApplyObsI Unit :=
  .over ⟨[], (), (rV, rrd)⟩ ⟨0x1000, 1, []⟩ ⟨false, rHdr, 24, rrd⟩ [] ⟨[], none⟩ (box 0)
    (rV, rrd) ⟨[(rV₁, rrd₁)], (), (rV₃, rrd₃)⟩ (.scalar ⟨[], (), (rV₃, rrd₃)⟩ [])

/-- **`lean_apply_2(rC, box 0, box 3)` among other threads, the release
after the code**: `OverReturn` runs at the view the other thread's step
leaves, so `rC` ends at `-1` (where no sequential application ends,
`rel_not_seq`). -/
theorem relApplyI₁ (E : RuntimeEnv A) :
    ApplyAuxI relSpecIs (ApplyPhaseB E) 3 0x40 [box 0, box 3] (rV, rrd) relObs₁
      (.ok (box 0, rV₃, rrd₃)) :=
  .over (by decide) rfl (by decide) ⟨(rV, rrd), rfl, rOverCall, rfl⟩
    ⟨relSpecI, by simp [relSpecIs], trivial, rfl, box_isScalar 0, .inl ⟨rfl, rfl, rfl⟩⟩
    ⟨(rV₃, rrd₃), rfl, rOverReturn⟩
    (.scalar (box_isScalar 0) ⟨(rV₃, rrd₃), rfl, by simp [DecEach, box_isScalar, ApplyGap.endAt]⟩)

/-- **Its domain**: `rDom`'s, each boundary's closure over the steps
`B₁` admits: at the code's end, both with no step and after the other
thread's release, the drop of `rC` exhausts nothing (`rC` at `-3` or
`-2`), and the rest's domain is the scalar round's. -/
theorem rDom₁ (E : RuntimeEnv A) :
    ApplyDomI A [] rQ rQ rhf relSpecIs E B₁ (fun _ _ => True) 3 rs 0x40 [box 0, box 3] := by
  simp only [ApplyDomI]
  intro es s hB hg
  obtain rfl := gap_nil (by decide) hB hg
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
  · intro _ w hw; rw [rRefs] at hw; cases hw
  · intro h; cases h
  · intro _ _ _; decide
  intro spec hS n V₀ rd₀ hoc s₁ hOE es e hB hg
  obtain rfl := gap_nil (by decide) hB hg
  simp only [relSpecIs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨rfl, rfl⟩ : V₀ = rV ∧ rd₀ = rrd := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs] at hoc
    exact ⟨hoc.1.trans (nil_view rV).symm, funext fun x => hoc.2.1 x fun _ _ _ h => absurd rfl h⟩
  have hV₁ : e.g.V = rV ∧ e.g.rd = rrd := by
    obtain ⟨-, _, _, _, _, _, rfl⟩ := hOE; exact ⟨rfl, rfl⟩
  rw [hV₁.1, hV₁.2]
  have hrest : ∀ σ₃ : RunState,
      ApplyDomI A [] rQ rQ rhf relSpecIs E B₁ (fun _ _ => True) 2 σ₃ (box 0)
        ([box 0, box 3].drop (1 - ([] : List Nat).length)) := fun σ₃ => by
    simp only [ApplyDomI]
    intro es s hB hg
    obtain rfl := gap_nil (by decide) hB hg
    rw [iteT (box_isScalar 0)]
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ => trivial⟩
    show DecEachDom A rQ rhf _ [box 3]
    simp only [DecEachDom]
    rw [iteT (box_isScalar 3)]
    trivial
  refine relLifts E hOE fun τ _ hne => ?_
  intro es x hB hg
  rcases hB with rfl | ⟨-, rfl⟩
  · cases hg
    exact ⟨fun _ _ => ⟨fun c hc => absurd hc (hne c), fun b _ _ hb => absurd hb (hne b)⟩,
      fun _ _ _ σ₃ _ => hrest σ₃⟩
  · cases hg with
    | cons _ hV _ hn =>
      cases hn
      have hne' : ∀ c, ¬ DropExhausts x.g.V.heap 0x40 c := fun c =>
        no_exhaust (by rw [hV]; exact rV₁_at) (by decide) c
      exact ⟨fun _ _ => ⟨fun c hc => absurd hc (hne' c), fun b _ _ hb => absurd hb (hne' b)⟩,
        fun _ _ _ σ₃ _ => hrest σ₃⟩

/-- **The transcript realized**: the code's empty observation, and the
other thread's release after it a step of theirs in the caller's frame
(`OtherStep.releaseLive`: the call, its caller's frame and the other
thread each hold one of `rC`'s three references). -/
theorem relEnvI₁ : ApplyEnvSteps A [] rQ rQ rhf B₁ rs 0x40 [box 0, box 3] relObs₁ := by
  refine ⟨.inl rfl, rs, .nil _, fun _ u hOE _ => ⟨.inl rfl, u, .nil _, fun _ => ⟨_, .nil _ _, ?_⟩⟩⟩
  have ha : ∀ q, argRefs [box 0] q ≤ u.mine q := fun q => by rw [argRefs_box0_zero]; omega
  have hX : ∀ ys, ys = [box 0] → u.resume (argRefs ys) (u.callee (argRefs ys)) = u := by
    rintro _ rfl; exact RunState.resume_callee ha
  rw [hX _ (by rfl)]
  intro hw
  obtain ⟨-, K, raw', mt, hK, hraw, rfl⟩ := hOE
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho, rfl⟩ := hK
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  obtain ⟨-, rfl, rfl⟩ := hraw.resolve_right fun ⟨_, h, _⟩ => absurd h (by decide)
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) hw.1 hw.2.1 hw.2.2.1 (a := 0x40)
    (o := rC) (rc' := -2) (by decide) (GState.not_reserved_nil rfl _) rfl (by decide) (by decide)
    (.inl (by decide)) rrel
  exact ⟨.inr ⟨rfl, rfl⟩, _, .cons hst rfl rfl (.nil _),
    fun _ u₃ _ => ⟨.inl rfl, u₃, .nil _, fun _ u' _ => ⟨.inl rfl, u', .nil _, trivial⟩⟩⟩

/-- **The release at the boundary, as one run of the caller's**
(`ApplyAuxI.nestRun`): from `rs`, to `rC` at `-1`. -/
theorem relApplyI₁_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x40 :: [box 0, box 3]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p rs u ∧
      u.g.V = rV₃ ∧ u.g.rd = rrd₃ ∧
      (∀ q, u.mine q + argRefs (0x40 :: [box 0, box 3]) q = rs.mine q + resultRefs (box 0) q) ∧
      u.g.CallIdle := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, -⟩ :=
    ApplyAuxI.nestRun (fun _ h => h) (fun _ h h' => absurd h h') (relApplyI₁ E) rs rfl rfl (rDom₁ E)
      relEnvI₁ rdisc rlaid rtoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hm, hi⟩

end LeanObjectModelTests.ApplyI
