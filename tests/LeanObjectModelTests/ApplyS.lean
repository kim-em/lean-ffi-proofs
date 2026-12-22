/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.ApplyI

/-!
# Other threads' steps inside an application's phases (`ApplyS.lean`)

Non-vacuity of A3d-3b's stepped phases (`ApplyPhaseS`, `ApplyEnvStepsS`,
`ApplyDomS`) and of their embedding of A3d-3a's batch ones:

- **the embedding**: `ApplyAuxI.nestRunS_batch` has `ApplyAuxI.nestRun`'s
  statement (`nestRunS_batch_type`), and A3d-3a's nested runs
  (`relApplyI_run`, `fApplyI_run`) follow from it (`relApplyS_run`,
  `fApplyS_run`); their domains as stepped ones (`rDomS`, `fDomS`);
- **the arguments' guard** (`gDom`): a scalar application's domain at
  any state of `rV`, its continuation the call's exact accounting
  (`u.mine 0x40 + 1 = σ.mine 0x40`), discharged through `ApplyDomS`'s
  guard that the call holds `f` and the arguments at the dispatch; where
  the call does not hold them the guard fails and so does the
  continuation (`gGuard_needed`);
- **phases of no operation**: a scalar round of scalar arguments
  (`noOps`), and `fix_args`'s abort (`abortS`, `abortS_iff`); a gap
  before a phase's first operation is no `ApplyPhaseS` log
  (`leading_gap_not`).
-/

namespace LeanObjectModelTests.ApplyS

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.OwnApply LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLiftI.Release LeanObjectModelTests.ApplyI

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The embedding -/

/-- The stepped corollary has the batch theorem's statement exactly. -/
theorem nestRunS_batch_type :
    type_of% @ApplyAuxI.nestRunS_batch = type_of% @ApplyAuxI.nestRun := rfl

/-- `relApplyI_run` through the stepped phases. -/
theorem relApplyS_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x40 :: [box 0, box 3]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p rs u ∧
      u.g.V = rV₃ ∧ u.g.rd = rrd₃ ∧
      (∀ q, u.mine q + argRefs (0x40 :: [box 0, box 3]) q = rs.mine q + resultRefs (box 0) q) ∧
      u.g.CallIdle := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, -⟩ :=
    ApplyAuxI.nestRunS_batch (fun _ h => h) (fun _ h h' => absurd h h') (relApplyI E) rs rfl rfl (rDomI E)
      relEnvI rdisc rlaid rtoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hm, hi⟩

/-- `fApplyI_run` through the stepped phases. -/
theorem fApplyS_run (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, fs.mine q - argRefs (0x40 :: [box 0]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p fs u ∧
      u.g.V = fV₂ ∧ u.g.rd = frd₂ ∧ u.g.CallIdle ∧ u.g.V.heap 0x40 = some fC₂ := by
  obtain ⟨c, p, u, hr, hV, hrd, -, -, hi, hK⟩ :=
    ApplyAuxI.nestRunS_batch (fun _ h => h) (fun _ h h' => absurd h h') (fApplyI E hE).2 fs rfl rfl (fDom E)
      fEnv fdisc flaid ftoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), argRefs_box0_zero]
        simp only [fs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hi, hK⟩

/-- `rDomI` as a stepped domain, no step inside a phase. -/
theorem rDomS (E : RuntimeEnv A) :
    ApplyDomS A [] rQ rQ rhf relSpecIs E (fun _ es => es = []) ApplyNoInner (fun _ _ => True) 3 rs 0x40
      [box 0, box 3] :=
  ApplyDomI.toS _ _ _ _ (rDomI E)

/-- `fDom` as a stepped domain: its continuation `fK` (`fC` at `-1`)
at every end, the packable base asked of `fix_args` as a whole. -/
theorem fDomS (E : RuntimeEnv A) :
    ApplyDomS A [] rQ rQ rhf relSpecIs E B₂ ApplyNoInner fK 2 fs 0x40 [box 0] :=
  ApplyDomI.toS _ _ _ _ (fDom E)

/-! ## The arguments' guard -/

/-- `rC` (at `-3`) dropped once exhausts nothing, and touches no
protected object of a positive count. -/
theorem rDropDom {g : GState} (hV : g.V = rV) : DropDom rQ g 0x40 := by
  rw [DropDom, hV]
  refine ⟨fun c hc => absurd hc (no_exhaust (o := rC) rfl (by decide) c), fun x ox hx ho hpos => ?_⟩
  subst hx
  rw [show rV.heap 0x40 = some rC from rfl] at ho
  cases ho
  exact absurd hpos (by decide)

/-- **The guard discharges the continuation**: `lean_apply_1(box 0, rC)`
from any state of `rV`, no other threads' step anywhere, its
continuation the call's exact accounting of its drop of `rC`, which
holds because the call holds `rC` at the dispatch (`ApplyDomS`'s guard).
-/
theorem gDom (E : RuntimeEnv A) (σ : RunState) (hV : σ.g.V = rV) :
    ApplyDomS A [] rQ rQ rhf relSpecIs E (fun _ es => es = []) ApplyNoInner
      (fun _ u => u.mine 0x40 + 1 = σ.mine 0x40) 1 σ (box 0) [0x40] := by
  intro es s hB htr hw
  subst hB; cases htr
  rw [iteT (box_isScalar 0)]
  intro ps hps
  have hps' : ps = [.dec 0x40] := by
    simp only [ApplyPhaseProg, Option.some.injEq] at hps
    rw [← hps]; rfl
  subst hps'
  intro g e hg htr _ t _
  simp only at hg
  subst hg; cases htr
  refine ⟨rDropDom hV, fun u' hpost _ _ es u hB htr => ?_⟩
  subst hB; cases htr
  obtain ⟨L₂, -, rfl⟩ := hpost
  have h1 := hw 0x40
  rw [show argRefs [box 0, 0x40] 0x40 = 1 by decide] at h1
  show σ.mine 0x40 - single 0x40 0x40 + 1 = σ.mine 0x40
  rw [show single 0x40 0x40 = 1 by decide]
  omega

/-- A state of `rV` at which the call does not hold `rC`. -/
def σ₀ : RunState := { rs with mine := fun _ => 0 }

/-- **Where the call does not hold the arguments**, the guard fails, and
so does the continuation at every end of the call's drop. -/
theorem gGuard_needed :
    ¬ (∀ q, argRefs [box 0, 0x40] q ≤ σ₀.mine q) ∧
      ∀ t u, ApplyPrimPost (.dec 0x40) σ₀ t u → ¬ u.mine 0x40 + 1 = σ₀.mine 0x40 := by
  refine ⟨fun h => absurd (h 0x40) (by decide), fun t u hpost => ?_⟩
  obtain ⟨L₂, -, rfl⟩ := hpost
  simp [σ₀]

/-! ## Phases of no operation -/

/-- A scalar round of scalar arguments has no operation: its phase is
its start, with an empty log. -/
theorem noOps (E : RuntimeEnv A) (s : ApplySnap) :
    ApplyPhaseS A E (.scalar [box 0, box 3]) s [] (.ok s) :=
  ⟨[], s, by simp [ApplyPhaseProg, box_isScalar], rfl, by simp, .nil s, fun _ _ _ h => by cases h⟩

/-- `fix_args`'s abort: no operation and no log. -/
theorem abortS (E : RuntimeEnv A) (s : ApplySnap) :
    ApplyPhaseS A E (.underAbort 0x40 [box 0]) s [] .abort := ⟨rfl, rfl⟩

/-- Its only outcome. -/
theorem abortS_iff (E : RuntimeEnv A) (s : ApplySnap) (log : ApplyPhaseLog)
    (out : Outcome ApplySnap) :
    ApplyPhaseS A E (.underAbort 0x40 [box 0]) s log out ↔ out = .abort ∧ log = [] := Iff.rfl

/-- **No gap before a phase's first operation**: those steps are the
boundary's. -/
theorem leading_gap_not (E : RuntimeEnv A) (v t : ApplySnap) (log : ApplyPhaseLog)
    (out : Outcome ApplySnap) :
    ¬ ApplyPhaseS A E (.scalar [0x40]) (rV, rrd) (([v], t) :: log) out := by
  rintro ⟨_, _, -, -, h, -⟩
  exact absurd (h _ rfl) (by simp)

end LeanObjectModelTests.ApplyS
