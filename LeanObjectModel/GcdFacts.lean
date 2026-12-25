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
(`gcdSkel_newton_second`), decided on symbolic powers. `recip`'s events on
the original divisor never reach its base and are balanced, `k` retains,
the truncation and `k` drops, at fuel 64 for any `Nat` operand
(`gcdRecipEvs_noBase`, `gcdRecipEvs_shape64`, `gcdRecipEvs_fuel`,
`gcdBitLen_le_of_isNat`); a successful Newton division's estimate and
product are successful computations (`gcdNewtonCore_ok`,
`gcdFinBranch_mul_ok`); a `Nat` object's runtime `BigNat` exists
(`gcdBig_isSome_iff`; on 64-bit platforms, `gcdBig_isSome_of_val`).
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

/-! ### `recip`'s events on the original divisor -/

/-- `recip` never reaches its base on the original divisor: at a bit
length of at least 2112, a precision of 2048 or more misses the base and
a smaller one truncates. -/
theorem gcdRecipEvs_noBase {o : GcdOrigin} {m : Nat} (hm : 2112 ≤ m) :
    ∀ fuel L, ∀ e ∈ gcdRecipEvs o m fuel L, ∀ sh, e ≠ .recipBase o sh := by
  intro fuel
  induction fuel with
  | zero => intro L e he; simp [gcdRecipEvs] at he
  | succ fuel ih =>
    intro L e he sh
    simp only [gcdRecipEvs] at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp
    · split at he
      · omega
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at he
        rcases he with (rfl | he) | rfl
        · simp
        · exact ih _ e he sh
        · simp

/-- The invariant of `recip`'s precision: below `2^f * M + 2`, `M` the
truncation margin, `f` more levels truncate. -/
theorem gcdRecipEvs_fuel_aux {o : GcdOrigin} {m : Nat} (hm : 2112 ≤ m) :
    ∀ f L, L < 2 ^ f * (m - 66) + 2 → ∀ k,
      gcdRecipEvs o m (f + 1 + k) L = gcdRecipEvs o m (f + 1) L := by
  intro f
  induction f with
  | zero =>
    intro L hL k
    have h : L + 64 < m := by simp at hL; omega
    rw [show 0 + 1 + k = k + 1 by omega]
    simp only [gcdRecipEvs, h, ite_true]
  | succ f ih =>
    intro L hL k
    have eq : ∀ f L, gcdRecipEvs o m (f + 1) L = if L + 64 < m then [.recipTrunc o]
        else if L < 2048 then [.recipBase o (m % 64 != 0)]
        else .recipRetain o :: gcdRecipEvs o m f (L / 2 + 1) ++ [.recipDrop o] := fun _ _ => rfl
    rw [show f + 1 + 1 + k = (f + 1 + k) + 1 by omega, eq (f + 1 + k) L, eq (f + 1) L]
    split
    · rfl
    · split
      · rfl
      · have hL' : L / 2 + 1 < 2 ^ f * (m - 66) + 2 := by
          rw [Nat.pow_succ] at hL
          have : L / 2 < 2 ^ f * (m - 66) + 1 := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            rw [Nat.mul_comm (2 ^ f) 2, Nat.mul_assoc] at hL
            omega
          omega
        rw [ih _ hL' k]

/-- **Fuel 64 suffices** for `recip`'s events on a divisor of at least
2112 bits at any precision below `2^63` (a `BigNat`'s bit length is at
most `8 * Big.maxBytes = 2^63`): more fuel changes nothing. -/
theorem gcdRecipEvs_fuel {o : GcdOrigin} {m L : Nat} (hm : 2112 ≤ m) (hL : L < 2 ^ 63) (k : Nat) :
    gcdRecipEvs o m (64 + k) L = gcdRecipEvs o m 64 L := by
  have h : L < 2 ^ 63 * (m - 66) + 2 := by
    have : 1 ≤ m - 66 := by omega
    have := Nat.mul_le_mul_left (2 ^ 63) this
    omega
  have := gcdRecipEvs_fuel_aux (o := o) hm 63 L h k
  rwa [show 63 + 1 + k = 64 + k by omega] at this

/-! ### A successful Newton division reads only successful results -/

open Lean.Runtime.Big in
/-- On a successful `divModNewton`, the reciprocal and the product that
form the estimate `gcdFinOf` reads succeed. -/
theorem gcdNewtonCore_ok {a b : BigNat} (h : (divModNewton a b).ok) :
    (gcdNewtonCore a b fun q => pure (gcdFinBranch a b q)).ok := by
  rw [gcdNewtonCore_finish] at h
  simp only [gcdNewtonCore, bind, Res.bind, pure, Res.pure] at h ⊢
  exact ⟨h.1, h.2.1, trivial⟩

open Lean.Runtime.Big in
/-- On a successful finish past its size check, the product succeeds. -/
theorem gcdFinBranch_mul_ok {a b q : BigNat} (h : (newtonFinish a b q).ok)
    (hf : gcdFinBranch a b q ≠ .fallback) : (mul q b).ok := by
  rw [gcdFinBranch_spec] at h
  revert h
  cases e : gcdFinBranch a b q with
  | fallback => exact absurd e hf
  | down => intro h; exact h.1
  | up => intro h; exact h.1

/-! ### A value object's runtime `BigNat` -/

/-- A `Nat` object's bytes are within the runtime's bound on the 64-bit
platform, so its `BigNat` exists (runtime-to-grammar evidence, for 64-bit
platforms). -/
theorem gcdBig_isSome_of_val {H : LeanHeap} {w n : Nat} (h64 : System.Platform.numBits = 64)
    (h : GcdVal H w n) : (gcdBig n).isSome := by
  apply gcdBig_isSome
  have := h.2
  simp only [Lean.Runtime.Big.maxBytes, h64, Layout.bigMaxBytes, ite_true] at this ⊢
  exact this

/-- **`recip`'s events on the original divisor are balanced**: `k`
retains, the truncation, `k` drops, at a divisor of at least 2112 bits
and a precision the fuel covers. -/
theorem gcdRecipEvs_shape {o : GcdOrigin} {m : Nat} (hm : 2112 ≤ m) :
    ∀ f L, L < 2 ^ f * (m - 66) + 2 → ∃ k,
      gcdRecipEvs o m (f + 1) L =
        List.replicate k (.recipRetain o) ++ .recipTrunc o :: List.replicate k (.recipDrop o) := by
  intro f
  induction f with
  | zero =>
    intro L hL
    have h : L + 64 < m := by simp at hL; omega
    exact ⟨0, by simp [gcdRecipEvs, h]⟩
  | succ f ih =>
    intro L hL
    have eq : ∀ f L, gcdRecipEvs o m (f + 1) L = if L + 64 < m then [.recipTrunc o]
        else if L < 2048 then [.recipBase o (m % 64 != 0)]
        else .recipRetain o :: gcdRecipEvs o m f (L / 2 + 1) ++ [.recipDrop o] := fun _ _ => rfl
    rw [eq (f + 1) L]
    split
    · exact ⟨0, rfl⟩
    · split
      · omega
      · have hL' : L / 2 + 1 < 2 ^ f * (m - 66) + 2 := by
          rw [Nat.pow_succ] at hL
          have : L / 2 < 2 ^ f * (m - 66) + 1 := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            rw [Nat.mul_comm (2 ^ f) 2, Nat.mul_assoc] at hL
            omega
          omega
        obtain ⟨k, hk⟩ := ih _ hL'
        refine ⟨k + 1, ?_⟩
        rw [hk]
        rw [List.replicate_succ' (n := k) (a := GcdEv.recipDrop o)]
        simp [List.replicate_succ]

/-- At fuel 64, for a precision up to `2^63 + 1` (a `BigNat`'s bit
length is at most `2^63`). -/
theorem gcdRecipEvs_shape64 {o : GcdOrigin} {m L : Nat} (hm : 2112 ≤ m) (hL : L ≤ 2 ^ 63 + 1) :
    ∃ k, gcdRecipEvs o m 64 L =
      List.replicate k (.recipRetain o) ++ .recipTrunc o :: List.replicate k (.recipDrop o) := by
  have h : L < 2 ^ 63 * (m - 66) + 2 := by
    have : 1 ≤ m - 66 := by omega
    have := Nat.mul_le_mul_left (2 ^ 63) this
    omega
  exact gcdRecipEvs_shape hm 63 L h

/-- A `Nat`'s bit length is at most `2^63`: a small one's below 64, a
big one's bytes at most `Layout.bigMaxBytes + 1`. -/
theorem gcdBitLen_le_of_isNat {H : LeanHeap} {w x : Nat} (h : IsNat H w x) : gcdBitLen x ≤ 2 ^ 63 := by
  unfold gcdBitLen
  split
  · omega
  · rename_i hx
    unfold IsNat at h
    split at h
    · rename_i hs
      unfold SmallNat Layout.maxSmallNat at hs
      have h63 : x < 2 ^ 63 := by omega
      have := (Nat.log2_lt hx).2 h63
      have : (63 : Nat) < 2 ^ 63 := Nat.lt_two_pow_self
      omega
    · have hb := h.2
      simp only [bigNatBytes_length, Layout.bigMaxBytes] at hb
      have hd : 64 * digitCount x ≤ 2 ^ 63 := by omega
      have := (Nat.log2_lt hx).2 (digitCount_spec x)
      omega

/-- On any platform, `gcdBig n` exists exactly within the runtime's
bound. -/
theorem gcdBig_isSome_iff (n : Nat) :
    (gcdBig n).isSome ↔ (bigNatBytes n).length ≤ Lean.Runtime.Big.maxBytes + 1 := by
  unfold gcdBig
  split
  · rename_i h; simp only [Option.isSome_some, true_iff]; exact h
  · rename_i h; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact h

end LeanObjectModel
