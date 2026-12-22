/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.Closure
import LeanObjectModelTests.OwnNest

/-!
# `lean_apply_n` as one caller run, on a small heap

Non-vacuity of `OwnApply.lean`:
- `ApplyAux.nestRun` over two rounds, on `OwnNest`'s fixture: the
  exclusive identity closure `eC` applied to two scalars, through
  `apply_oversat` (`eC` retired, the identity's run tied to its
  contract's outcome, `CodeRunsAt`, the block freed), then the result,
  a scalar, applied to the rest (the scalar arm, nothing dropped), with
  every domain of `ApplyDom` discharged, the second round's at every
  state reached;
- a resumed drop that frees (`OverCall.composeRun`): a capture-free
  multi-threaded closure outside the protected objects, at count `-2`,
  one reference the call's and one another thread's; `apply_oversat`
  keeps it over the identity's call, during which the other thread
  releases its reference (an `OtherStep`, the count to `-1`), so that
  the drop after the call frees it, its domain at the code's end
  (`ResumeDropOK`) met and the entry-decided rest derived.
-/

namespace LeanObjectModelTests.OwnApply

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv LeanObjectModelTests.OwnNest

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Two rounds of `lean_apply_n` -/

/-- The view after `apply_oversat` of `eC`: retired, then freed. -/
def V₃ : AllocView := { V.retire 0x40 24 with pending := (V.retire 0x40 24).pending.erase (0x40, 24) }

theorem eOverReturn :
    OverReturn false 0x40 eHdr 24 rd (V.retire 0x40 24) rd V₃ rd := by
  unfold OverReturn
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteT (show eHdr.rc = 1 from rfl)]
  exact ⟨by simp [AllocView.retire, V], fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- `lean_apply_2(eC, box 0, box 3)`: `apply_oversat` calls the identity
with `box 0`, frees `eC`'s block, and applies the result, a scalar, to
`box 3`, which drops nothing. -/
theorem eApply (E : RuntimeEnv A) :
    ApplyAux idSpecs E 3 0x40 [box 0, box 3] V rd (.ok (box 0, V₃, rd)) := by
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  refine ⟨eHdr, 0x1000, 1, [], rfl, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨idSpec, rfl, 24, V.retire 0x40 24, rd, eOverCall, trivial,
    .inr ⟨box 0, V.retire 0x40 24, rd, V₃, rd, ⟨⟨[], none⟩, rfl, rfl, rfl, rfl⟩, eOverReturn, ?_⟩⟩
  rw [iteT (box_isScalar 0)]
  refine ⟨rfl, ?_⟩
  first | trivial | (simp [DecEach, box_isScalar]) | exact ⟨rfl, rfl⟩

/-- The identity's run, from any entry: no step, holding nothing (its
argument a scalar) at its end. -/
theorem idRuns {P : RunState → Prop} (hP : ∀ t, P t) (V₀ : AllocView) (rd₀ : ByteReader) :
    CodeRunsAt A Q caller s idSpec [box 0] V₀ rd₀ P := by
  intro c p τ _ hV hrd _ _ _ _ g V₂ rd₂ hpost
  obtain ⟨obs, -, hg, rfl, rfl⟩ := hpost
  simp only [List.cons.injEq, and_true] at hg
  subst hg
  refine ⟨_, _, τ.callee (argRefs [box 0]), .done _, hV, hrd, funext fun q => ?_, hP _⟩
  show argRefs [box 0] q = resultRefs (box 0) q
  simp only [argRefs, resultRefs]
  by_cases e : q = box 0
  · subst e; simp [box_isScalar]
  · by_cases hs : IsScalar q
    · simp [hs, e]
    · simp only [hs, ↓reduceIte, e, false_and]
      exact List.count_eq_zero.mpr (by simp [e])

/-- **Two rounds of `lean_apply_n` as one caller run**
(`ApplyAux.nestRun`), every domain discharged. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A Q caller) (OtherStep A Q caller) c p s u ∧ u.g.V = V₃ ∧ u.g.rd = rd ∧
      (∀ q, u.mine q + argRefs [0x40, box 0, box 3] q = s.mine q + resultRefs (box 0) q) ∧
      u.g.V.heap 0x40 = none ∧ u.mine 0x40 = 0 ∧ u.mine 0x300 = 1 := by
  have hdom : ApplyDom A Q caller idSpecs E 3 s 0x40 [box 0, box 3] := by
    simp only [ApplyDom]
    rw [iteF (show ¬ IsScalar 0x40 by decide)]
    intro hdr fn ar fixed ho
    rw [show s.g.V.heap 0x40 = some eC from rfl] at ho
    cases ho
    simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
    refine ⟨fun q hq h0 _ => hcom_C q hq h0, fun _ => notQ (by decide) (by decide),
      fun _ => ⟨StaleOnly.nil _, fun h => nomatch h⟩, fun h => absurd rfl h, ?_⟩
    refine ⟨fun h => (nomatch h), fun _ h => absurd rfl h, fun spec hS n V₀ rd₀ _ => ?_⟩
    simp only [idSpecs, ↓reduceIte, Option.some.injEq] at hS
    subst hS
    refine ⟨idRuns (fun _ _ h => absurd rfl h) V₀ rd₀, fun g V₂ rd₂ V₃' rd₃' hpost _ c p τ _ _ _ => ?_⟩
    obtain ⟨obs, -, hg, -, -⟩ := hpost
    have hg' : [box 0] = [g] := hg
    simp only [List.cons.injEq, and_true] at hg'
    subst hg'
    rw [iteT (box_isScalar 0)]
    show DecEachDom A Q caller τ [box 3]
    simp only [DecEachDom]
    rw [iteT (box_isScalar 3)]
    trivial
  obtain ⟨c, p, u, hrun, hV, hrd, hm, -⟩ := ApplyAux.nestRun 3 s (eApply E) hdom disc laid toks
    (fun q => by
      refine cases4 (P := fun q => argRefs [0x40, box 0, box 3] q ≤ s.mine q) (by decide)
        (by decide) (by decide) (by decide) (fun q h => ?_) q
      obtain ⟨h1, -, -, -⟩ := h
      rw [argRefs_cons_obj (by decide), argRefs_scalars]; simp [single, h1])
  have h40 := hm 0x40
  have h300 := hm 0x300
  refine ⟨c, p, u, hrun, hV, hrd, hm, by rw [hV]; simp [V₃, AllocView.retire, LeanHeap.erase], ?_, ?_⟩
  · rw [argRefs_cons_obj (by decide), argRefs_scalars] at h40
    have : resultRefs (box 0) 0x40 = 0 := by simp [resultRefs, box_isScalar]
    have : s.mine 0x40 = 1 := by decide
    simp [single] at h40; omega
  · rw [argRefs_cons_obj (by decide), argRefs_scalars] at h300
    have : resultRefs (box 0) 0x300 = 0 := by simp [resultRefs, box_isScalar]
    have : s.mine 0x300 = 1 := by decide
    simp [single] at h300; omega

end LeanObjectModelTests.OwnApply
