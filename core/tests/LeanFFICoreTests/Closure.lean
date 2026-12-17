/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICore

/-!
# Closures (milestone 5)

An extern that applies a closure argument, and completed thunks.
-/

namespace LeanFFICoreTests

open LeanFFI

/-- `applyTo(f, n) = lean_apply_1(f, n)` for an owned closure `f`
representing `g : Nat → Nat` and a small `n`: the result represents
`g n`, whether `f` is exclusive or shared. -/
theorem applyTo_correct {S : CodeSpecs} {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader}
    {f n r : Nat} {g : Nat → Nat} (hf : IsFun S V.heap f g) (hn : SmallNat n)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → 0 < hdr.rc ∧ f ∉ fixed)
    (h : Apply1 S E f (box n) V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g n) r := by
  have hb : LeanRepr.boxed V.heap n (box n) := (IsNat.small hn).mpr rfl
  refine apply1_correct hf (nat_dom n ?_) hb hst (fun c hc => ?_) h
  · have : limbCount n ≤ 1 := by
      simp only [limbCount, Layout.limbBits]
      split
      · omega
      · have := Nat.log2_lt (n := n) (k := 63) (by omega) |>.mpr (by
          simp only [SmallNat, Layout.maxSmallNat] at hn; omega)
        omega
    omega
  · -- a tagged scalar has an empty footprint
    exfalso
    have key : ∀ c, Footprint V.heap (box n) c → False := by
      intro c hc
      induction hc with
      | root h => exact h.2 (h.1 ▸ box_isScalar n)
      | edge _ _ _ ih => exact ih
    exact key c hc

/-- A forced thunk at 0x40 holding the small `Nat` 7, and its closure
slot null. -/
def forced : LeanHeap := LeanHeap.ofList [(0x40, (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [box 7, 0]))]

example {rd rd' : ByteReader} {V' : AllocView} {r : Nat}
    (h : ThunkGet 0x40 (.ofHeap forced) rd (.ok (r, V', rd'))) : r = box 7 := by
  have ht : IsForcedThunk forced 0x40 (7 : Nat) :=
    ⟨by decide, _, _, _, _, rfl, rfl, by decide, (IsNat.small (by decide)).mpr rfl⟩
  have := (thunkGet_correct ht h).1
  exact ((IsNat.small (by decide)).mp this)

end LeanFFICoreTests
