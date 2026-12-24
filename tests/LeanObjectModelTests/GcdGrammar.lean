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
- **The end of a run**: `(2^63, 0)`'s skeleton and its expansion, the
  reservation required, the empty word rejected; a small result boxed last.
- **The Newton finish's drops** in each branch's order, the reversed
  orders rejected, symbolically at the estimate's branch.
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


/-! ## The end of a run

`a = 2^63` (the least heap `Nat`), `b = 0`: the loop exits at once, the
result is the heap operand, its final retain the call's own and no box,
and the reservation is the result (`GcdReturn`). The empty word is no
expansion. `(2^64, 3)`: a small result, boxed last. -/

/-- The events of `(2^63, 0)`: the retain of `a`, `b`'s conversion, the
state, then the exit's teardown. -/
def endEvs : List GcdEv :=
  [.retainOp .opA, .convOp .convB, .adoptState, .retainResult .opA, .retireFinal,
    .dropFinal0 .opA, .retireZero, .linkZero, .freeFinal, .freeZero]

theorem endSkel (n : Nat) : gcdSkel (n + 1) (2 ^ 63) 0 [] = (endEvs, .done) := by
  have h : ¬ SmallNat (2 ^ 63) := not_smallNat_two_pow (by omega)
  have h0 : SmallNat 0 := by decide
  simp [gcdSkel, gcdLoop, h, h0, endEvs]

/-- Its whole-step expansion. -/
def endWord : List GcdAct :=
  [.inc .refA .imm, .bindConv .b, .adoptState, .inc .st0 .imm, .retireFinal, .dec .fin0 .whole,
    .retireZero, .linkZero, .freeFinal, .freeZero]

theorem endExpands : GcdExpands (2 ^ 63) 0 [] endWord :=
  ⟨1, endEvs, endSkel 0,
    .cons (.retainA .imm) (.cons .convB (.cons .adoptState (.cons (.retainResult .imm)
      (.cons .retireFinal (.cons (.dropFinal0 .whole) (.cons .retireZero (.cons .linkZero
        (.cons .freeFinal (.cons .freeZero .nil)))))))))⟩

/-- An expansion has an action per event other than a guard. -/
theorem evsExp_length_le {es : List GcdEv} {w : List GcdAct} (h : GcdEvsExp es w) :
    (es.filter fun e => match e with | .finGuard _ => false | _ => true).length ≤ w.length := by
  induction h with
  | nil => simp
  | @cons e es acts rest he _ ih =>
    cases he <;> (try cases ‹GcdRetExp _ _›) <;> (try cases ‹GcdDropExp _ _›) <;> simp_all <;> omega

/-- The end-cursor negative: the empty word expands no skeleton of `(2^63, 0)`. -/
theorem not_expands_nil : ¬ GcdExpands (2 ^ 63) 0 [] [] := by
  rintro ⟨fuel, evs, h, he⟩
  cases fuel with
  | zero => simp [gcdSkel, gcdLoop, not_smallNat_two_pow (show 63 ≤ 63 by omega)] at h
  | succ n =>
    rw [endSkel n] at h
    cases h
    have := evsExp_length_le he
    simp [endEvs] at this

/-- A small result: the run completes and ends with the box. -/
example : (gcdSkel 200 (2 ^ 64) 3 []).2 = .done := by decide
example : (gcdSkel 200 (2 ^ 64) 3 []).1.getLast? = some (.boxResult .scratch) := by decide

/-- The reservation of `(2^63, 0)`'s result is required: `none` is rejected. -/
example (r : Nat) (ro : Option Nat) :
    (if SmallNat (Nat.gcd (2 ^ 63) 0) then ro = none else ro = some r) ↔ ro = some r := by
  rw [Nat.gcd_zero_right]
  split
  · exact absurd ‹_› (not_smallNat_two_pow (k := 63) (by omega))
  · exact Iff.rfl

/-! ## The Newton finish's drops, in their branch's order

`.down` drops the divisor then the dividend (`Big/Div.c:2728-2729`),
`.up` the dividend then the divisor (2719, 2721); the reversed orders are
not the skeleton's, whatever the origins. -/

/-- The Newton prefix of a division. -/
def newtonPre (oy : GcdOrigin) (x y : Nat) : List GcdEv :=
  .retainNewton oy :: gcdRecipEvs oy (gcdBitLen y) 64 (gcdBitLen x - gcdBitLen y + 1)

theorem down_events {ox oy : GcdOrigin} {x y : Nat} {rest : List GcdFin}
    (hN : gcdNewton x y) (hd : gcdFinOf x y = .down) :
    gcdDivEvs ox oy x y (.down :: rest) =
      (newtonPre oy x y ++ [.finGuard .down, .finDropY oy, .finDropX ox, .publishScratch],
        .done, .scratch, rest) := by
  simp [gcdDivEvs, hN, hd, newtonPre]

theorem up_events {ox oy : GcdOrigin} {x y : Nat} {rest : List GcdFin}
    (hN : gcdNewton x y) (hu : gcdFinOf x y = .up) :
    gcdDivEvs ox oy x y (.up :: rest) =
      (newtonPre oy x y ++ [.finGuard .up, .finDropX ox, .finDropY oy, .publishScratch],
        .done, .scratch, rest) := by
  simp [gcdDivEvs, hN, hu, newtonPre]

theorem down_not_reversed {ox oy : GcdOrigin} {x y : Nat} {rest : List GcdFin}
    (hN : gcdNewton x y) (hd : gcdFinOf x y = .down) :
    (gcdDivEvs ox oy x y (.down :: rest)).1 ≠
      newtonPre oy x y ++ [.finGuard .down, .finDropX ox, .finDropY oy, .publishScratch] := by
  rw [down_events hN hd]
  simp

theorem up_not_reversed {ox oy : GcdOrigin} {x y : Nat} {rest : List GcdFin}
    (hN : gcdNewton x y) (hu : gcdFinOf x y = .up) :
    (gcdDivEvs ox oy x y (.up :: rest)).1 ≠
      newtonPre oy x y ++ [.finGuard .up, .finDropY oy, .finDropX ox, .publishScratch] := by
  rw [up_events hN hu]
  simp

end LeanObjectModel.GcdGrammarTests
