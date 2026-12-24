/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Tests for `GcdGrammar`

The finish's branches, the choices the skeleton accepts, and Newton reach:
- **`.fallback` on literal `BigNat`s**, kernel-checked by `decide` and by
  `rfl` with no premise: the size check reads only byte counts, which
  reduce. `.down` and `.up` go through `cmp` and `mul`, whose `USize`
  arithmetic the kernel does not reduce (`USize` is
  `BitVec System.Platform.numBits`), so their small-value tests are
  theorems over the runtime's value lemmas, in later work.
- **A wrong choice is `.badChoice`**, for every Newton pair, symbolically
  (`badChoice_of_ne`).
- **Newton-size reach of `.down` and `.up`** through `gcdFinOf`, on the
  real runtime: build-time evaluation (`#guard`), not a theorem. Each
  branch is still proved through the branch-mapping theorem
  (`gcdFinBranch_spec`). The divisor `yD = 2^24575 + 3^8001 + 9` has 24576
  bits; the dividend `kD * yD - 1`, `kD = 2^24577 + 5^3`, takes `.down`,
  and `kD * yD` takes `.up`.
-/

namespace LeanObjectModel.GcdGrammarTests

open Lean.Runtime.Big LeanObjectModel

/-- A literal `BigNat` of `k` zero limbs, built from its bytes (no
`gcdBig`, no runtime operation). -/
def litZ (k : Nat) (hk : k ≤ 4) : BigNat :=
  ⟨⟨(List.replicate (8 * k) (0 : UInt8)).toArray⟩, by simp [ByteArray.size],
    by rcases System.Platform.numBits_eq with h | h <;> simp [ByteArray.size, maxBytes, h] <;> omega⟩

/-- `.fallback`: an estimate of four limbs for a one-limb divisor and an
empty dividend fails the size check. -/
theorem fallback_decide :
    gcdFinBranch (litZ 0 (by decide)) (litZ 1 (by decide)) (litZ 4 (by decide)) = .fallback := by
  decide

theorem fallback_rfl :
    gcdFinBranch (litZ 0 (by decide)) (litZ 1 (by decide)) (litZ 4 (by decide)) = .fallback :=
  rfl

/-- The fallback branch maps to the basecase (`gcdFinBranch_spec`). -/
example : newtonFinish (litZ 0 (by decide)) (litZ 1 (by decide)) (litZ 4 (by decide)) =
    divModBasecase (litZ 0 (by decide)) (litZ 1 (by decide)) := by
  rw [gcdFinBranch_spec, fallback_rfl]

/-- A finish choice other than the estimate's branch ends the division
`.badChoice`. -/
theorem badChoice_of_ne {ox oy : GcdOrigin} {x y : Nat} {f : GcdFin} {rest : List GcdFin}
    (hN : gcdNewton x y) (hf : f ≠ gcdFinOf x y) :
    (gcdDivEvs ox oy x y (f :: rest)).2.1 = .badChoice := by
  simp [gcdDivEvs, hN, hf]

/-- Every Newton pair has a choice that is rejected. -/
theorem exists_badChoice {ox oy : GcdOrigin} {x y : Nat} (hN : gcdNewton x y) :
    ∃ f, (gcdDivEvs ox oy x y [f]).2.1 = .badChoice := by
  cases h : gcdFinOf x y with
  | fallback => exact ⟨.down, badChoice_of_ne hN (by simp [h])⟩
  | down => exact ⟨.up, badChoice_of_ne hN (by simp [h])⟩
  | up => exact ⟨.down, badChoice_of_ne hN (by simp [h])⟩

/-! ## Newton-size reach: build-time evaluation (`#guard`), not a theorem -/

/-- The divisor: 24576 bits. -/
def yD : Nat := 2 ^ 24575 + 3 ^ 8001 + 9
/-- The quotient scale. -/
def kD : Nat := 2 ^ 24577 + 5 ^ 3
/-- The `.down` dividend. -/
def xDown : Nat := kD * yD - 1
/-- The `.up` dividend. -/
def xUp : Nat := kD * yD

#guard gcdBitLen yD = 24576
#guard decide (gcdNewton xDown yD)
#guard decide (gcdNewton xUp yD)
#guard gcdFinOf xDown yD = .down
#guard gcdFinOf xUp yD = .up
-- the other dividends of the family also take `.down`
#guard (List.range 5).all fun i => gcdFinOf ((2 ^ 24577 + 5 ^ (1000 * i + 3)) * yD - 1) yD = .down

-- the skeleton accepts the actual branch and rejects the others
#guard (gcdDivEvs .opA .opB xDown yD [.down]).2.1 = .done
#guard (gcdDivEvs .opA .opB xDown yD [.up]).2.1 = .badChoice
#guard (gcdDivEvs .opA .opB xDown yD [.fallback]).2.1 = .badChoice
#guard (gcdDivEvs .opA .opB xUp yD [.up]).2.1 = .done
#guard (gcdDivEvs .opA .opB xUp yD [.down]).2.1 = .badChoice

-- through the call: the first division's finish guard, then no Newton
#guard (gcdSkel 2 xDown yD [.down]).1.contains (.finGuard .down)
#guard (gcdSkel 2 xUp yD [.up]).1.contains (.finGuard .up)
#guard (gcdSkel 2 xDown yD [.up]).2 = .badChoice

end LeanObjectModel.GcdGrammarTests
