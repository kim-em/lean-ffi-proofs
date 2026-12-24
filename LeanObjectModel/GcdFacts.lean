/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdGrammar

/-!
# Facts about the gcd grammar (not trusted)

The Newton finish's branch is the runtime's: `gcdNewtonCore` is
`divModNewton` with its finish a continuation (`gcdNewtonCore_finish`),
`gcdFinBranch` names the arm `newtonFinish` takes (`gcdFinBranch_spec`,
full `Res` equality), and `gcdBig n` holds `n` (`gcdBig_val`). The
skeleton reaches Newton with an original operand as divisor
(`gcdSkel_newton_second`), decided on symbolic powers.
-/

@[expose] public section

namespace LeanObjectModel

/-! ### The finish's branch is the runtime's (untrusted) -/

theorem gcdBig_bytes {n : Nat} {b : Lean.Runtime.Big.BigNat} (h : gcdBig n = some b) :
    b.bytes.data.toList = bigNatBytes n := by
  unfold gcdBig at h
  split at h
  · cases h; rfl
  · cases h

/-- `gcdBig n`'s value is `n`: its little-endian bytes read back. -/
theorem gcdBig_val {n : Nat} {b : Lean.Runtime.Big.BigNat} (h : gcdBig n = some b) :
    ofLeBytes b.bytes.data.toList = n := by
  rw [gcdBig_bytes h, ofLeBytes_bigNatBytes]

theorem gcdBig_isSome {n : Nat} (h : (bigNatBytes n).length ≤ Lean.Runtime.Big.maxBytes + 1) :
    (gcdBig n).isSome := by
  simp only [gcdBig, h, dite_true, Option.isSome_some]

theorem gcdNewtonCore_finish (a b : Lean.Runtime.Big.BigNat) :
    Lean.Runtime.Big.divModNewton a b = gcdNewtonCore a b (Lean.Runtime.Big.newtonFinish a b) := rfl

open Lean.Runtime.Big in
theorem gcdFinBranch_spec (a b q : BigNat) :
    newtonFinish a b q = match gcdFinBranch a b q with
      | .fallback => divModBasecase a b
      | .down => (mul q b).bind fun qb => pure (newtonDown a b q qb)
      | .up => (mul q b).bind fun qb => newtonUp b q (sub a qb) := by
  unfold newtonFinish gcdFinBranch
  by_cases h₁ : q.n + b.n ≤ a.n + 2
  · by_cases h₂ : (cmp (mul q b).get a == .gt) = true
    · simp only [h₁, h₂, ite_true, bind, Res.bind]
    · simp only [h₁, h₂, ite_true, ite_false, Bool.false_eq_true, bind, Res.bind]
  · simp only [h₁, ite_false]

theorem gcdBitLen_two_pow (k : Nat) : gcdBitLen (2 ^ k) = k + 1 := by
  have h : 2 ^ k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)
  simp only [gcdBitLen, h, ite_false, Nat.log2_two_pow]

theorem not_smallNat_two_pow {k : Nat} (h : 63 ≤ k) : ¬ SmallNat (2 ^ k) := by
  unfold SmallNat Layout.maxSmallNat
  have : 2 ^ 63 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h
  omega

/-- A real input reaches Newton with the tracked `a` as divisor at the
second iteration: the first division moves `a` (`x < y`), the second
dispatches to Newton on `(b, a)`, retains `a` for `recip` at `L = 24577`,
which retains it for a child at `L = 12289` that truncates it, then drops
it after the child, and stops at the finish's guard. -/
theorem gcdSkel_newton_second (x y : Nat) (hx : x = 2 ^ 24575) (hy : y = 2 ^ 49151) :
    gcdSkel 2 x y [] =
      ([.retainOp .opA, .retainOp .opB, .adoptState,
        .retireState, .freeState, .retainDiv .opB, .dropDivisor .opB .lt,
        .publishMoved .opA, .retireResult, .dropQuot, .initSlot0, .readoptResult,
        .retireState, .freeState, .retainDiv .opA,
        .retainNewton .opA, .recipRetain .opA, .recipTrunc .opA, .recipDrop .opA],
       .needsFinish) := by
  have sx : ¬ SmallNat x := hx ▸ not_smallNat_two_pow (k := 24575) (by omega)
  have sy : ¬ SmallNat y := hy ▸ not_smallNat_two_pow (k := 49151) (by omega)
  have bx : gcdBitLen x = 24576 := hx ▸ gcdBitLen_two_pow 24575
  have bY : gcdBitLen y = 49152 := hy ▸ gcdBitLen_two_pow 49151
  have lt : x < y := by
    have h := Nat.pow_lt_pow_right (a := 2) (m := 24575) (n := 49151) (by omega) (by omega)
    rw [← hx, ← hy] at h
    exact h
  have x0 : x ≠ 0 := hx ▸ Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 24575)
  have y0 : y ≠ 0 := hy ▸ Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 49151)
  have mod : x % y = x := Nat.mod_eq_of_lt lt
  have n1 : ¬ gcdNewton x y := by unfold gcdNewton; rw [bx, bY]; decide
  have n2 : gcdNewton y x := by unfold gcdNewton; rw [bx, bY]; decide
  have b1 : gcdBasecase x y = .lt := by simp only [gcdBasecase, lt, ite_true]
  clear hx hy
  unfold gcdSkel
  simp only [sx, sy, and_false, ite_false]
  rw [show (2 : Nat) = 0 + 1 + 1 from rfl]
  unfold gcdLoop
  simp only [y0, ite_false]
  unfold gcdDivEvs
  simp only [n1, ite_false, b1]
  simp only [ite_true, mod]
  unfold gcdLoop
  simp only [x0, ite_false]
  unfold gcdDivEvs
  simp only [n2, ite_true, bx, bY, reduceCtorEq, ite_false]
  decide

end LeanObjectModel
