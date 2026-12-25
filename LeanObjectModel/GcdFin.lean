/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdFacts
public import LeanObjectModelVerif.Init.Data.Nat.Big.Bits

/-!
# The Newton finish's branch on a run that fits (not trusted)

On the toolchain's value lemmas (`LeanObjectModelVerif`, the copies of
lean4's big-number proofs): `gcdBig n` is a normalized `BigNat` of value
`n` and `digitCount n` digits (`gcdBig_spec`, from the little-endian bytes,
`leBytes_readU64`), so for `n ≠ 0` its bit length is `gcdBitLen n`
(`gcdBig_bitLen`). On a Newton pair whose dividend fits,
`(2 * decLimbs x + 8) * 8 ≤ maxBytes`, on any platform, both conversions
succeed (`gcdBig_isSome_of_fit`) and the estimate `divModNewton` computes
is below `2 ^ (n - m + 1)` and passes the size check, so the finish's
branch is not `.fallback` (`gcdFinOf_ne_fallback`). A `Nat` object's
`BigNat` exists on 64-bit platforms (`gcdBig_isSome_of_isNat`).
-/

@[expose] public section

namespace LeanObjectModel

open Lean.Runtime.Big

/-! ### Little-endian bytes as digits -/

/-- Byte `i` of `leBytes m v`, past its end `0`, is `v`'s byte `i` when
`v` fits. -/
theorem leBytes_getD (m v i : Nat) (hv : v < 2 ^ (8 * m)) :
    (((leBytes m v)[i]?).getD 0).toNat = v / 2 ^ (8 * i) % 256 := by
  induction m generalizing v i with
  | zero =>
    have : v = 0 := by simpa using hv
    subst this; simp [leBytes]
  | succ m ih =>
    cases i with
    | zero => simp [leBytes, UInt8.toNat_ofNat']
    | succ i =>
      have hv' : v / 256 < 2 ^ (8 * m) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        have : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by
          rw [Nat.mul_succ, Nat.pow_add]
        omega
      simp only [leBytes, List.getElem?_cons_succ]
      rw [ih _ _ hv', Nat.div_div_eq_div_mul]
      congr 2
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]

/-- A byte array's `[i]!` over its list, `0` past the end. -/
theorem byteArray_getElem! (l : List UInt8) (i : Nat) :
    (⟨l.toArray⟩ : ByteArray)[i]! = (l[i]?).getD 0 := by
  by_cases h : i < l.length
  · rw [getElem!_pos (⟨l.toArray⟩ : ByteArray) i (by simpa [ByteArray.size] using h)]
    simp [ByteArray.getElem_eq_getElem_data, List.getElem?_eq_getElem h]
  · rw [getElem!_neg (⟨l.toArray⟩ : ByteArray) i (by simpa [ByteArray.size] using h)]
    simp [List.getElem?_eq_none (by omega : l.length ≤ i)]; rfl

/-- The 64-bit word at byte `8 * j` of `leBytes m v`: `v`'s digit `j`. -/
theorem leBytes_readU64 (m v j : Nat) (hv : v < 2 ^ (8 * m)) :
    (ByteArray.readU64 ⟨(leBytes m v).toArray⟩ (j * 8)).toNat = v / 2 ^ (64 * j) % 2 ^ 64 := by
  have hb : ∀ k, k < 8 → ∀ s : UInt64, s.toNat = 8 * k →
      (⟨(leBytes m v).toArray⟩ : ByteArray)[j * 8 + k]! =
        ((UInt64.ofNat (v / 2 ^ (64 * j))) >>> s).toUInt8 := by
    intro k hk s hs
    apply UInt8.toNat_inj.mp
    rw [byteArray_getElem!, leBytes_getD _ _ _ hv]
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := 8 * k) (by omega), UInt64.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl]
    have e1 : 2 ^ 64 = 2 ^ (8 * k) * 2 ^ (64 - 8 * k) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e1, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 64 * j + 8 * k = 8 * (j * 8 + k) by omega]
    have hd : 256 ∣ 2 ^ (64 - 8 * k) := by
      have : 64 - 8 * k = 8 + (56 - 8 * k) := by omega
      rw [this, Nat.pow_add]; exact Nat.dvd_mul_right _ _
    rw [Nat.mod_mod_of_dvd _ hd]
  have h0 : (⟨(leBytes m v).toArray⟩ : ByteArray)[j * 8]! =
      (UInt64.ofNat (v / 2 ^ (64 * j))).toUInt8 := by
    have := hb 0 (by decide) 0 rfl
    simpa using this
  unfold ByteArray.readU64
  rw [h0, hb 1 (by decide) 8 rfl, hb 2 (by decide) 16 rfl, hb 3 (by decide) 24 rfl,
    hb 4 (by decide) 32 rfl, hb 5 (by decide) 40 rfl, hb 6 (by decide) 48 rfl,
    hb 7 (by decide) 56 rfl, ByteArray.combine_bytes64, UInt64.toNat_ofNat']

/-- **`gcdBig n` is `n`'s normalized `BigNat`**: `digitCount n` digits,
value `n`, no leading zero digit. -/
theorem gcdBig_spec {n : Nat} {a : BigNat} (h : gcdBig n = some a) :
    a.n = digitCount n ∧ a.val = n ∧ a.IsNorm := by
  unfold gcdBig at h
  split at h
  · cases h
    rename_i hsz
    have hv : n < 2 ^ (8 * (8 * digitCount n)) := by
      have := digitCount_spec n
      rwa [← Nat.mul_assoc]
    have hn : BigNat.n ⟨⟨(bigNatBytes n).toArray⟩, by simp [ByteArray.size, bigNatBytes_length],
        by simpa [ByteArray.size] using hsz⟩ = digitCount n := by
      simp [BigNat.n, ByteArray.size, bigNatBytes_length]
    have hdig : ∀ j, j < digitCount n →
        BigNat.digit ⟨⟨(bigNatBytes n).toArray⟩, by simp [ByteArray.size, bigNatBytes_length],
          by simpa [ByteArray.size] using hsz⟩ j = n / 2 ^ (64 * j) % 2 ^ 64 := by
      intro j hj
      unfold BigNat.digit
      simp only [hn, hj, ↓reduceIte]
      exact leBytes_readU64 _ _ _ hv
    have hup : ∀ k, k ≤ digitCount n →
        BigNat.valUpTo ⟨⟨(bigNatBytes n).toArray⟩, by simp [ByteArray.size, bigNatBytes_length],
          by simpa [ByteArray.size] using hsz⟩ k = n % 2 ^ (64 * k) := by
      intro k
      induction k with
      | zero => intro _; simp [BigNat.valUpTo, Nat.mod_one]
      | succ k ih =>
        intro hk
        rw [BigNat.valUpTo, ih (by omega), hdig k (by omega),
          show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add, Nat.mod_mul, Nat.mul_comm (_ % 2 ^ 64)]
    refine ⟨hn, ?_, ?_⟩
    · rw [BigNat.val, hn, hup _ (Nat.le_refl _)]
      exact Nat.mod_eq_of_lt (digitCount_spec n)
    · unfold BigNat.IsNorm
      rw [hn]
      by_cases h0 : n = 0
      · left; simp [digitCount, h0]
      · right
        have hd : 0 < digitCount n := by simp [digitCount, h0]
        rw [hdig _ (by omega)]
        have hlow : 2 ^ (64 * (digitCount n - 1)) ≤ n := by
          have : 64 * (digitCount n - 1) ≤ n.log2 := by
            simp only [digitCount, h0, ite_false]; omega
          exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) (Nat.log2_self_le h0)
        have hhigh : n / 2 ^ (64 * (digitCount n - 1)) < 2 ^ 64 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            show 64 + 64 * (digitCount n - 1) = 64 * digitCount n by omega]
          exact digitCount_spec n
        rw [Nat.mod_eq_of_lt hhigh]
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega : 1 * 2 ^ (64 * (digitCount n - 1)) ≤ n)
        omega
  · cases h

/-- `gcdBig n`'s bit length is `gcdBitLen n`, for `n ≠ 0`. -/
theorem gcdBig_bitLen {n : Nat} {a : BigNat} (h : gcdBig n = some a) (hn : n ≠ 0) :
    (bitLen a).toNat = gcdBitLen n := by
  obtain ⟨-, hv, hN⟩ := gcdBig_spec h
  rw [bitLen_spec a hN (by omega), hv]
  simp [gcdBitLen, hn]

/-! ### The estimate passes the size check -/

/-- The finish's branch is not `.fallback` on a Newton pair at given
conversions whose dividend fits (`2 * decLimbs x + 8` digits' bytes within
`maxBytes`, as `divModNewton_ok`): the estimate is below `2 ^ (n - m + 1)`,
for bit lengths `n` and `m`, so its digits and the divisor's are at most
the dividend's plus two. -/
theorem gcdFinOf_ne_fallback_of_gcdBig {x y : Nat} {a b : BigNat} (hx : gcdBig x = some a)
    (hy : gcdBig y = some b) (hN : gcdNewton x y) (hfit : (2 * decLimbs x + 8) * 8 ≤ maxBytes) :
    gcdFinOf x y ≠ .fallback := by
  obtain ⟨anx, avx, ha⟩ := gcdBig_spec hx
  obtain ⟨-, bvy, hb⟩ := gcdBig_spec hy
  have hy0 : y ≠ 0 := by intro h; simp [gcdNewton, gcdBitLen, h] at hN
  have hx0 : x ≠ 0 := by intro h; simp [gcdNewton, gcdBitLen, h] at hN
  have hmn : (bitLen b).toNat + 24576 ≤ (bitLen a).toNat := by
    rw [gcdBig_bitLen hx hx0, gcdBig_bitLen hy hy0]; exact hN.2
  have hapos : 0 < a.val := by omega
  have hbpos : 0 < b.val := by omega
  have hfit' : (2 * a.n + 8) * 8 ≤ maxBytes := by rw [anx]; exact hfit
  clear hfit
  obtain ⟨-, nle, nlt, -⟩ := bitLen_facts a ha hapos
  obtain ⟨-, -, mlt, -⟩ := bitLen_facts b hb hbpos
  have sb := BigNat.n_le_of_lt_two_pow b hb _ mlt
  have hsz := maxBytes_lt'
  have := a.n_le
  unfold gcdFinOf
  rw [hx, hy]
  simp only [gcdNewtonCore, Res.bind_get]
  generalize bitLen b = m at *
  generalize bitLen a = n at *
  have hL : (n - m + 1).toNat = n.toNat - m.toNat + 1 := by
    rw [toNat_succ_of_lt_size (by
        rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega),
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]
  generalize n - m + 1 = L at *
  obtain ⟨-, xn, xl⟩ := recip_ok L.toNat b L rfl hb hbpos (by omega)
  generalize (recip b L).get = r at *
  have sx := BigNat.n_le_of_lt_two_pow r xn (L.toNat + 2)
    (Nat.lt_of_le_of_lt xl (Nat.pow_lt_pow_right (by decide) (by omega)))
  have e64 : (64 : USize).toNat = 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have hL64 : (L + 64).toNat = L.toNat + 64 := by rw [toNat_add_of_lt_size (by omega), e64]
  have hs : (if n > L + 64 then n - (L + 64) else 0).toNat ≤ n.toNat ∧
      n.toNat - (if n > L + 64 then n - (L + 64) else 0).toNat ≤ L.toNat + 64 ∧
      ((if n > L + 64 then n - (L + 64) else 0).toNat = 0 ∨
        (if n > L + 64 then n - (L + 64) else 0).toNat = n.toNat - (L.toNat + 64)) := by
    split
    · next hgt =>
      have := USize.lt_iff_toNat_lt.mp hgt
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]
      omega
    · next hgt =>
      have := not_lt_toNat hgt
      simp only [USize.toNat_zero]
      omega
  generalize (if n > L + 64 then n - (L + 64) else 0) = s at *
  obtain ⟨sav, san⟩ := val_shiftRight a s
  have hsv : (shiftRight a s).val < 2 ^ (n.toNat - s.toNat) := by
    rw [sav, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le nlt (Nat.pow_le_pow_right (by decide) (by omega))
  have ssa := BigNat.n_le_of_lt_two_pow _ san (L.toNat + 64)
    (Nat.lt_of_lt_of_le hsv (Nat.pow_le_pow_right (by decide) (by omega)))
  have okM := mul_ok (shiftRight a s) r san xn (by omega)
  obtain ⟨pv, pn⟩ := val_mul (shiftRight a s) r san xn okM
  generalize (mul (shiftRight a s) r).get = P at *
  have hP : P.val < 2 ^ (n.toNat - s.toNat + (L.toNat + 1)) := by
    rw [pv, Nat.pow_add]
    calc (shiftRight a s).val * r.val ≤ (shiftRight a s).val * 2 ^ (L.toNat + 1) :=
          Nat.mul_le_mul_left _ xl
      _ < 2 ^ (n.toNat - s.toNat) * 2 ^ (L.toNat + 1) :=
          Nat.mul_lt_mul_of_pos_right hsv (Nat.two_pow_pos _)
  have ht : (m + L - s).toNat = m.toNat + L.toNat - s.toNat := by
    have hmL : (m + L).toNat = m.toNat + L.toNat := toNat_add_of_lt_size (by omega)
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), hmL]
  obtain ⟨qv, qn⟩ := val_shiftRight P (m + L - s)
  have hq : (shiftRight P (m + L - s)).val < 2 ^ (n.toNat - m.toNat + 1) := by
    rw [qv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ht]
    exact Nat.lt_of_lt_of_le hP (Nat.pow_le_pow_right (by decide) (by omega))
  have sq := BigNat.n_le_of_lt_two_pow _ qn _ hq
  generalize shiftRight P (m + L - s) = q at *
  have hc : q.n + b.n ≤ a.n + 2 := by omega
  unfold gcdFinBranch
  simp only [hc, ↓reduceIte]
  split <;> simp

/-! ### On 64-bit platforms, for `Nat` objects -/

/-- A `Nat` object's `BigNat` exists on 64-bit platforms, small or big. -/
theorem gcdBig_isSome_of_isNat {H : LeanHeap} {w n : Nat} (h64 : System.Platform.numBits = 64)
    (h : IsNat H w n) : (gcdBig n).isSome := by
  unfold IsNat at h
  split at h
  · rename_i hs
    apply gcdBig_isSome
    unfold SmallNat Layout.maxSmallNat at hs
    have hd : digitCount n ≤ 1 := by
      unfold digitCount
      split
      · omega
      · rename_i hn
        have := (Nat.log2_lt hn).2 (by omega : n < 2 ^ 63)
        omega
    simp only [bigNatBytes_length, maxBytes, h64, ite_true, Nat.reducePow]
    omega
  · exact gcdBig_isSome_of_val h64 h

/-! ### The conversions follow from the bounds -/

/-- On a Newton pair whose dividend fits, both conversions succeed: the
dividend's bytes are within `maxBytes`, and the divisor has at most the
dividend's digits. -/
theorem gcdBig_isSome_of_fit {x y : Nat} (hN : gcdNewton x y)
    (hfit : (2 * decLimbs x + 8) * 8 ≤ maxBytes) :
    (gcdBig x).isSome ∧ (gcdBig y).isSome := by
  unfold decLimbs at hfit
  have hx0 : x ≠ 0 := by intro h; simp [gcdNewton, gcdBitLen, h] at hN
  have hy0 : y ≠ 0 := by intro h; simp [gcdNewton, gcdBitLen, h] at hN
  have hl : y.log2 + 24576 ≤ x.log2 := by
    have := hN.2; simp only [gcdBitLen, hx0, hy0, ite_false] at this; omega
  have hd : digitCount y ≤ digitCount x := by
    simp only [digitCount, hx0, hy0, ite_false]; omega
  refine ⟨gcdBig_isSome ?_, gcdBig_isSome ?_⟩ <;> rw [bigNatBytes_length] <;> omega

/-- **The finish's branch is not `.fallback`** on a Newton pair whose
dividend fits, `(2 * decLimbs x + 8) * 8 ≤ maxBytes`, on any platform: the
conversions succeed (`gcdBig_isSome_of_fit`) and the estimate passes the
size check (`gcdFinOf_ne_fallback_of_gcdBig`). -/
theorem gcdFinOf_ne_fallback {x y : Nat} (hN : gcdNewton x y)
    (hfit : (2 * decLimbs x + 8) * 8 ≤ maxBytes) : gcdFinOf x y ≠ .fallback := by
  obtain ⟨hx, hy⟩ := gcdBig_isSome_of_fit hN hfit
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hy
  exact gcdFinOf_ne_fallback_of_gcdBig ha hb hN hfit

end LeanObjectModel
