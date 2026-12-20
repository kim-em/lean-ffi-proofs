/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

/-!
# Every `Float` is the value of its bits

`Float.ofBits x.toBits = x`, and the same for `Float32`, for the pinned
toolchain's float model. `Float.Model.Format.Valid` excludes exactly the
non-canonical NaN encodings, which are the only ones `pack ∘ unpack`
changes. This gives the non-vacuity of the float representations
(`LeanObjectModel.Repr`).
-/

public section

namespace LeanObjectModel.FloatBits

open Float.Model.UnpackedFloat

theorem sign_toBitVec_ofBitVec : ∀ v : BitVec 1, (Sign.ofBitVec v).toBitVec = v := by
  decide

theorem packComponents_unpack {spec : Float.Model.Format} (b : BitVec spec.numBits) :
    packComponents spec (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) = b := by
  rw [packComponents, sign_toBitVec_ofBitVec]
  have hn : spec.numBits = 1 + spec.exponentBits + spec.mantissaBitsWithoutImplicit := rfl
  ext i hi
  simp only [unpackSign, unpackExponent, unpackMantissa, BitVec.getElem_append,
    BitVec.getElem_extractLsb']
  split
  · simp [BitVec.getLsbD_eq_getElem hi]
  · split
    · rw [BitVec.getLsbD_eq_getElem (by omega)]
      congr 1; omega
    · rw [BitVec.getLsbD_eq_getElem (by omega)]
      congr 1; omega

theorem pack_unpack {spec : Float.Model.Format} (b : BitVec spec.numBits) (h : spec.Valid b) :
    pack spec (unpack spec b) = b := by
  have hc := packComponents_unpack b
  have hN := h.eq_packedNaN
  have he4 : 4 ≤ 2 ^ spec.exponentBits := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) spec.he
    simpa using this
  have hmb : (unpackMantissa b).toNat < 2 ^ spec.mantissaBitsWithoutImplicit :=
    (unpackMantissa b).isLt
  have heb : (unpackExponent b).toNat < 2 ^ spec.exponentBits := (unpackExponent b).isLt
  simp only [unpack]
  by_cases hE : unpackExponent b = -1#_
  · rw [ite_eq_left hE]
    by_cases hM : unpackMantissa b = 0#_
    · rw [ite_eq_left hM, pack, packedInfinity]
      conv => rhs; rw [← hc, hE, hM]
      rfl
    · rw [ite_eq_right hM, pack]
      exact (hN hE hM).symm
  · rw [ite_eq_right hE]
    by_cases hE0 : unpackExponent b = 0#_
    · rw [ite_eq_left hE0]
      by_cases hM : unpackMantissa b = 0#_
      · rw [dite_eq_left hM, pack, packedZero]
        conv => rhs; rw [← hc, hE0, hM]
        rfl
      · have hM' : (unpackMantissa b).toNat ≠ 0 := by
          intro h0; apply hM; exact BitVec.eq_of_toNat_eq (by simpa using h0)
        have hE0' : (unpackExponent b).toNat = 0 := by rw [hE0]; rfl
        rw [dite_eq_right hM, pack]
        simp only
        rw [ite_eq_right, ite_eq_right]
        · conv => rhs; rw [← hc]
          rw [hE0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        · rw [Float.Model.Format.mantissaBits]
          have := (Nat.log2_lt hM').2 hmb
          omega
        · rw [hE0']
          omega
    · rw [ite_eq_right hE0]
      have hEn1 : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := by
        intro h1; apply hE
        apply BitVec.eq_of_toNat_eq
        rw [h1, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
      have hE0' : (unpackExponent b).toNat ≠ 0 := by
        intro h0; apply hE0; exact BitVec.eq_of_toNat_eq (by simpa using h0)
      have hm : (1#1 ++ unpackMantissa b).toNat =
          2 ^ spec.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append_eq_mul_add]; simp
      rw [pack]
      simp only
      rw [ite_eq_right, ite_eq_left]
      · conv => rhs; rw [← hc]
        congr 1
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · apply BitVec.eq_of_toNat_eq
          rw [hm, BitVec.toNat_ofNat, Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hmb]
          simp [Nat.mod_eq_of_lt hmb]
      · have : (1#1 ++ unpackMantissa b).toNat.log2 = spec.mantissaBitsWithoutImplicit := by
          rw [hm, Nat.log2_eq_iff (by omega)]
          constructor
          · omega
          · rw [Nat.pow_succ]; omega
        rw [this, Float.Model.Format.mantissaBits]; omega
      · omega


theorem model_ofBits_toBits (x : Float.Model) : Float.Model.ofBits x.toBits = x := by
  cases x with
  | mk b hv =>
    simp only [Float.Model.ofBits, Float.Model.pack, pack_unpack _ hv]

theorem model32_ofBits_toBits (x : Float32.Model) : Float32.Model.ofBits x.toBits = x := by
  cases x with
  | mk b hv =>
    simp only [Float32.Model.ofBits, Float32.Model.pack, pack_unpack _ hv]

theorem float_ofBits_toBits (x : Float) : Float.ofBits x.toBits = x := by
  cases x with
  | ofModel m => simp only [Float.ofBits, Float.toBits, model_ofBits_toBits]

theorem float32_ofBits_toBits (x : Float32) : Float32.ofBits x.toBits = x := by
  cases x with
  | ofModel m => simp only [Float32.ofBits, Float32.toBits, model32_ofBits_toBits]


end LeanObjectModel.FloatBits
