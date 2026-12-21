/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigNum

/-!
# The other big-number entry points (milestone 5)

The contracts of the big-number functions of `lean.h` that
`LeanObjectModel.BigNum` does not cover, for the pinned runtime
(v4.38.0-rc1), in the same style: domains limited by `TempSafe`, results
fresh (`NewBig`) or shared (`SharedBig`), an abort wherever the runtime
may run out of memory, and every other runtime failure (a panic that
is not an out-of-memory end) outside the domain.
- `lean_nat_big_succ` and the inline `lean_nat_succ`;
- `lean_int_big_neg` and the inline `lean_int_neg`;
- `lean_nat_big_land`, `lean_nat_big_lor`, `lean_nat_big_xor` and the
  inline `lean_nat_land`, `lean_nat_lor`, `lean_nat_lxor`;
- `lean_nat_big_shiftl`, `lean_nat_big_shiftr` and the inline
  `lean_nat_shiftl`, `lean_nat_shiftr`;
- `lean_nat_pow` and `lean_nat_gcd`, which `lean.h` calls for every
  argument (there is no inline fast path);
- `lean_cstr_to_nat` and `lean_cstr_to_int` (from a C string), and
  `lean_nat_big_to_decimal` (to a `String`).

Line numbers are those of `Init/Data/Nat/BigRuntime.lean`,
`Init/Data/Nat/Big/*.lean`, `src/runtime/object.cpp` and `lean.h` at
v4.38.0-rc1.

Which results may be an argument: none but `lean_nat_gcd`'s. Each
digit loop writes a fresh `Big.zeros` buffer (`addCore`, `zipWith`,
`shiftLeft`, `shiftRight`, `mulCore`, `powLoop` through `mul`), and
`lean_int_big_neg` either appends the sign byte to its argument's bytes
or trims it off (`NumRepr.ofIntMag`, BigRuntime.lean:170-177): the
argument is borrowed and the export holds a temporary reference to it, so
it is never exclusive there and `ByteArray.push` and `ByteArray.shrink`
copy it. Euclid's loop (`Big.gcd`, Div.lean:314-319) returns its last
nonzero value, which is an argument's `BigNat` when no division changes
it (`gcd a 0 = a`, and `divMod`'s remainder of a smaller dividend is the
dividend itself, Div.lean:204-212), so `lean_nat_gcd` may return either
big argument with one more reference (`NatResultFrom [a1, a2]`).

The temporary references these exports take to their big arguments are
those of *Temporary references* (`LeanObjectModel.BigNum`), audited the
same way: at most one per big operand slot (`toBigNat` of a borrowed
argument passed on owned), one more for each of Euclid's loop variables
that is still the argument, plus the divisions' own (Newton division's
at most 56), so far below `tempDepth`.

The theorems: each contract's return represents the mathematical value
(`natSucc_correct`, `intNeg_correct`, `natLand_correct`,
`natLor_correct`, `natLxor_correct`, `natShiftl_correct`,
`natShiftr_correct`, `natPow_correct`, `natGcd_correct`,
`cstrToNat_correct`, `cstrToInt_correct`, `natBigToDecimal_correct`),
keeps the view consistent and produces only its result's reference;
and the domains and returns are non-vacuous (`NatResult.satisfiable`,
`IntResult.satisfiable`, `natBigToDecimal_satisfiable`,
`cstrToNat_dom`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Unary operations -/

/-- The domain of a unary `lean_nat_big_*` call: the argument represents
a `Nat`, with a `TempSafe` count. -/
def NatBigUnPre (a : Nat) (V : AllocView) : Prop := (∃ n, IsNat V.heap a n) ∧ TempSafe V.heap a

/-- `lean_nat_big_succ(a)` (BigRuntime.lean:480-481, `NumRepr.natSucc`,
250-251): the successor, fresh. `lean.h` calls it for a big `a` only;
the export computes it for any. -/
def NatBigSucc (E : RuntimeEnv A) (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n, IsNat V.heap a n ∧ NatResult E (n + 1) V rd out

/-- `lean_nat_succ(a)` (lean.h:1889-1894, inline): for a tagged scalar,
`lean_usize_to_nat(lean_unbox(a) + 1)`, else `lean_nat_big_succ`. -/
def NatSucc (E : RuntimeEnv A) (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a then USizeToNat E (UInt64.ofNat (unbox a + 1)) V rd out else NatBigSucc E a V rd out

/-- The domain of a unary `lean_int_big_*` call. -/
def IntBigUnPre (a : Nat) (V : AllocView) : Prop := (∃ i, IsInt V.heap a i) ∧ TempSafe V.heap a

/-- `lean_int_big_neg(a)` (BigRuntime.lean:554-555, `NumRepr.intNeg`,
353-355): the negation, fresh (the sign byte appended to, or trimmed
from, a copy of the magnitude; boxed when it is small, as for
`-2 ^ 31`). -/
def IntBigNeg (E : RuntimeEnv A) (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ i, IsInt V.heap a i ∧ IntResult E (-i) V rd out

/-- `lean_scalar_to_int64(a)` (lean.h:2125-2131) on the 64-bit target:
the low 32 bits of `lean_unbox(a)`, sign-extended. -/
def scalarToInt (w : Nat) : Int :=
  if unbox w % 2 ^ 32 < 2 ^ 31 then (unbox w % 2 ^ 32 : Nat) else (unbox w % 2 ^ 32 : Nat) - 2 ^ 32

/-- `lean_int_neg(a)` (lean.h:2153-2159, inline): for a tagged scalar,
`lean_int64_to_int(-lean_scalar_to_int64(a))`, else `lean_int_big_neg`. -/
def IntNeg (E : RuntimeEnv A) (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a then Int64ToInt E (Int64.ofInt (-scalarToInt a)) V rd out else IntBigNeg E a V rd out

/-! ## Bitwise operations -/

/-- `lean_nat_big_land(a1, a2)` (BigRuntime.lean:513-514, `Big.land`,
Basic.lean:524-526): bitwise and, fresh. Its domain is `NatBigPre`. -/
abbrev NatBigLand (E : RuntimeEnv A) := NatBigBinop (· &&& ·) E
/-- `lean_nat_big_lor(a1, a2)` (BigRuntime.lean:516-517). -/
abbrev NatBigLor (E : RuntimeEnv A) := NatBigBinop (· ||| ·) E
/-- `lean_nat_big_xor(a1, a2)` (BigRuntime.lean:519-520). -/
abbrev NatBigXor (E : RuntimeEnv A) := NatBigBinop (· ^^^ ·) E

/-- `lean_nat_land(a1, a2)` (lean.h:2018-2024, inline): for two tagged
scalars the `and` of the words, else `lean_nat_big_land`. -/
def NatLand (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (a1 &&& a2, V, rd) else NatBigLand E a1 a2 V rd out

/-- `lean_nat_lor(a1, a2)` (lean.h:2026-2032, inline): the `or` of the
words. -/
def NatLor (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (a1 ||| a2, V, rd) else NatBigLor E a1 a2 V rd out

/-- `lean_nat_lxor(a1, a2)` (lean.h:2034-2040, inline):
`lean_box(lean_unbox(a1) ^ lean_unbox(a2))`. -/
def NatLxor (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (box (unbox a1 ^^^ unbox a2), V, rd)
  else NatBigXor E a1 a2 V rd out

/-! ## Shifts -/

/-- `UINT_MAX`, `Big.uintMax`: the largest shift `lean_nat_big_shiftl`
and the largest exponent `lean_nat_pow` take. -/
def uintMax : Nat := 2 ^ 32 - 1

/-- The domain of `lean_nat_big_shiftl(a1, a2)`: both represent `Nat`s,
with `TempSafe` counts, and either `a1` is zero or the shift is at most
`UINT_MAX`; a nonzero value shifted further panics
(`lean_bignum_panic_exponent_too_big(0)`, object.cpp:1450-1453), not an
out-of-memory end. `lean.h` calls it for two scalars too, when the
inline shift would overflow. -/
def NatBigShiftlPre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧ (n1 = 0 ∨ n2 ≤ uintMax)) ∧
    TempSafe V.heap a1 ∧ TempSafe V.heap a2

/-- `lean_nat_big_shiftl(a1, a2)` (BigRuntime.lean:522-523,
`NumRepr.natShiftLeft`, 286-289): `lean_box(0)` for a zero `a1`, before
any allocation; otherwise `a1 * 2 ^ a2`, fresh. -/
def NatBigShiftl (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧
    if n1 = 0 then out = .ok (box 0, V, rd) else NatResult E (n1 <<< n2) V rd out

/-- The word `lean_nat_shiftl` computes for two tagged scalars,
`(size_t)(lean_unbox(a1) << lean_unbox(a2))`, for a shift below 64. -/
def shlWord (a1 a2 : Nat) : Nat := (unbox a1 <<< unbox a2) % 2 ^ 64

/-- `lean_nat_shiftl(a1, a2)` (lean.h:2055-2072, inline): a tagged zero
`a1` itself; for two tagged scalars with a shift below 64 whose word
shift `r` keeps every bit (`r >> s2 == s1`) and is small, `lean_box(r)`;
else `lean_nat_big_shiftl`. -/
def NatShiftl (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ unbox a1 = 0 then out = .ok (a1, V, rd)
  else if IsScalar a1 ∧ IsScalar a2 ∧ unbox a2 < 64 ∧ shlWord a1 a2 ≤ Layout.maxSmallNat ∧
      shlWord a1 a2 >>> unbox a2 = unbox a1 then out = .ok (box (shlWord a1 a2), V, rd)
  else NatBigShiftl E a1 a2 V rd out

/-- The domain of `lean_nat_big_shiftr(a1, a2)`: both represent `Nat`s,
with `TempSafe` counts. -/
def NatBigShiftrPre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2) ∧ TempSafe V.heap a1 ∧ TempSafe V.heap a2

/-- `lean_nat_big_shiftr(a1, a2)` (BigRuntime.lean:525-526,
`NumRepr.natShiftRight`, 291-293): `lean_box(0)` for a shift that is not
a tagged scalar, without reading `a1` (it exceeds the bit length of any
`Nat`, `natShiftr_correct`); otherwise `a1 / 2 ^ a2`, fresh. -/
def NatBigShiftr (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧
    if IsScalar a2 then NatResult E (n1 >>> n2) V rd out else out = .ok (box 0, V, rd)

/-- `lean_nat_shiftr(a1, a2)` (lean.h:2074-2083, inline): for two
tagged scalars, `lean_box` of the word shift, 0 for a shift of 64 or
more; else `lean_nat_big_shiftr`. -/
def NatShiftr (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then
    out = .ok (box (if unbox a2 < 64 then unbox a1 >>> unbox a2 else 0), V, rd)
  else NatBigShiftr E a1 a2 V rd out

/-! ## Powers and greatest common divisors -/

/-- The exponents `lean_nat_pow` answers without a panic
(`NumRepr.natPow`, BigRuntime.lean:295-307): an exponent above
`UINT_MAX` only for a base of 0 or 1, and for a base `2 ^ k` with
`k > 0` (computed by a shift of `k * e` bits) an exponent `e` with
`k * e` within a 64-bit `size_t`. Elsewhere it panics
(`lean_bignum_panic_exponent_too_big(1)`), not an out-of-memory end. -/
def PowOK (n1 n2 : Nat) : Prop :=
  (n2 ≤ uintMax → ∀ k, 0 < k → n1 = 2 ^ k → n2 ≤ (2 ^ 64 - 1) / k) ∧ (uintMax < n2 → n1 ≤ 1)

/-- The domain of `lean_nat_pow(a1, a2)`: both represent `Nat`s, with
`TempSafe` counts, and `PowOK`. -/
def NatPowPre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧ PowOK n1 n2) ∧
    TempSafe V.heap a1 ∧ TempSafe V.heap a2

/-- `lean_nat_pow(a1, a2)` (BigRuntime.lean:528-529, `NumRepr.natPow`,
295-307), on any `Nat`s: for an exponent above `UINT_MAX` (a base of 0
or 1, by the domain) `a1` itself, a tagged scalar, before any
allocation; otherwise `a1 ^ a2`, fresh. -/
def NatPow (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧
    if n2 ≤ uintMax then NatResult E (n1 ^ n2) V rd out else out = .ok (a1, V, rd)

/-- `lean_nat_gcd(a1, a2)` (BigRuntime.lean:534-535, `NumRepr.natGcd`,
315-317), on any `Nat`s, with the domain `NatBigShiftrPre`'s (both
represent `Nat`s, `TempSafe` counts): for two tagged scalars `lean_box`
of their gcd, without allocating; otherwise the gcd, fresh or either
argument with one more reference. -/
def NatGcd (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧
    if IsScalar a1 ∧ IsScalar a2 then out = .ok (box (Nat.gcd n1 n2), V, rd)
    else NatResultFrom [a1, a2] E (Nat.gcd n1 n2) V rd out

/-! ## Conversions from and to strings -/

/-- `rd` holds the NUL-terminated C string `bs` at `p`: its bytes, none of
them NUL, then a NUL, at a non-null address whose whole span through the
NUL is within the address profile `A` (`AddrProfile.RangeOK`: `strlen(p)`
reads it, and a standalone borrowed span, not under `AllocView.WF`, gets
its range from here). That the span is storage the caller may read (its
provenance) is the caller's obligation, as for every borrowed byte
range. -/
def CStrAt (A : AddrProfile) (rd : ByteReader) (p : Nat) (bs : List UInt8) : Prop :=
  BytesAt rd p (bs ++ [0]) ∧ (∀ c ∈ bs, c ≠ 0) ∧ 0 < p ∧ A.RangeOK p (bs.length + 1)

instance (A : AddrProfile) (rd : ByteReader) (p : Nat) (bs : List UInt8) :
    Decidable (CStrAt A rd p bs) := by
  unfold CStrAt; infer_instance

/-- An ASCII decimal digit. -/
def IsDigit (c : UInt8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

instance (c : UInt8) : Decidable (IsDigit c) := by unfold IsDigit; infer_instance

/-- The value of the decimal digits `bs`, most significant first. -/
def decimalValue (bs : List UInt8) : Nat := bs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- A decimal numeral (`Big.digitsFrom`): a nonempty sequence of digits. -/
def IsDecimal (bs : List UInt8) : Prop := bs ≠ [] ∧ ∀ c ∈ bs, IsDigit c

instance (bs : List UInt8) : Decidable (IsDecimal bs) := by unfold IsDecimal; infer_instance

/-- The domain of `lean_cstr_to_nat(p)`: `p` holds a C string that is a
decimal numeral, short enough for `lean_alloc_string`'s checked size
arithmetic (`lean_mk_string` copies it into a `String`). Any other
string panics (`lean_bignum_panic_invalid_numeral`, object.cpp:
1446-1448), not an out-of-memory end. -/
def CstrToNatPre (A : AddrProfile) (p : Nat) (rd : ByteReader) : Prop :=
  ∃ bs, CStrAt A rd p bs ∧ IsDecimal bs ∧ Layout.stringDataOff + bs.length + 1 < 2 ^ 64

/-- `lean_cstr_to_nat(p)` (object.cpp:1455-1457: `lean_mk_string`, then
`NumRepr.natOfDecimal`, BigRuntime.lean:195-198): the numeral's value,
fresh. The `String` and the digits' `ByteArray` are temporaries. -/
def CstrToNat (E : RuntimeEnv A) (p : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ bs, CStrAt A rd p bs ∧ NatResult E (decimalValue bs) V rd out

/-- An `Int` numeral (`NumRepr.intOfDecimal`, BigRuntime.lean:204-210):
a decimal numeral, after an optional `-`; and its value. -/
def IsIntDecimal (bs : List UInt8) : Prop :=
  match bs with
  | 45 :: ds => IsDecimal ds
  | ds => IsDecimal ds

instance (bs : List UInt8) : Decidable (IsIntDecimal bs) := by
  unfold IsIntDecimal; split <;> infer_instance

def intDecimalValue (bs : List UInt8) : Int :=
  match bs with
  | 45 :: ds => -(decimalValue ds : Int)
  | ds => decimalValue ds

/-- The domain of `lean_cstr_to_int(p)`, as `CstrToNatPre`'s. -/
def CstrToIntPre (A : AddrProfile) (p : Nat) (rd : ByteReader) : Prop :=
  ∃ bs, CStrAt A rd p bs ∧ IsIntDecimal bs ∧ Layout.stringDataOff + bs.length + 1 < 2 ^ 64

/-- `lean_cstr_to_int(p)` (object.cpp:1504-1506, through
`NumRepr.intOfDecimal`): the numeral's value, fresh (`-0` is 0). -/
def CstrToInt (E : RuntimeEnv A) (p : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ bs, CStrAt A rd p bs ∧ IntResult E (intDecimalValue bs) V rd out

/-- A string object holding `s`, as `lean_alloc_string` builds it
(lean.h:1579-1586): count 1, `m_cs_sz` 0 (`lean_alloc_object`), no
linearity mark, capacity `cap`. -/
def strObj (cap : Nat) (s : String) : Obj :=
  (⟨1, objectCsSz, 0, Layout.tagString⟩, .string cap s.length s.toUTF8.data.toList)

/-- A fresh allocator-backed object `o` at `r`: a fresh block filled
with `o` and published at count 1; besides its bytes only scratch
storage changes (`NewBig`'s shape, for any object). -/
def NewObj (E : RuntimeEnv A) (o : Obj) (V : AllocView) (rd : ByteReader) (r : Nat) (V' : AllocView)
    (rd' : ByteReader) : Prop :=
  V.FreshBlock E o.extent r ∧ ∃ rd₁, ScratchOnly E V rd rd₁ ∧ WritesOnly rd₁ rd' r o.extent ∧
    ObjAt A rd' r o ∧ V' = V.addObj r o

/-- A fresh `String` result holding `s`, or an abort. -/
def StringResult (E : RuntimeEnv A) (s : String) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => True
  | .ok (r, V', rd') => ∃ cap, s.utf8ByteSize + 1 ≤ cap ∧ NewObj E (strObj cap s) V rd r V' rd'

/-- `lean_nat_big_to_decimal(a)` (BigRuntime.lean:453-454,
`NumRepr.natToDecimal`, 212, `Big.toDecimal`, Div.lean:380-383), which
`Nat.repr` calls for a `Nat` of at least `2 ^ 64`: the decimal
representation, a fresh string (`renderDecimal` appends the chunks to a
copy of the top one). Its domain is `NatBigToDecimalPre`. -/
def NatBigToDecimal (E : RuntimeEnv A) (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n, IsNat V.heap a n ∧ StringResult E (Nat.repr n) V rd out

/-- `lean_nat_big_to_decimal`'s domain: a big `Nat` (not a tagged
scalar: for some, small ones, the export returns a cached string of
count 0, not a fresh one) with a `TempSafe` count. -/
def NatBigToDecimalPre (a : Nat) (V : AllocView) : Prop := NatBigUnPre a V ∧ ¬ IsScalar a

/-! ## Facts: the inline paths -/

theorem IsNat.box_of_small {H : LeanHeap} {n : Nat} (h : SmallNat n) : IsNat H (box n) n :=
  (IsNat.small h).mpr rfl

/-- A tagged scalar's result, with no write, is a `NatResult`'s return. -/
theorem NatResult.of_box {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {n : Nat}
    (h : SmallNat n) : NatResult E n V rd (.ok (box n, V, rd)) := by
  simp [NatResultFrom, BigResult, h, ScratchOnly]

theorem IntResult.of_box {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {i : Int}
    (h : SmallInt i) : IntResult E i V rd (.ok (box (i % 2 ^ 32).toNat, V, rd)) := by
  simp [IntResultFrom, BigResult, h, ScratchOnly]

/-- `lean_usize_to_nat` returns the representation of `n`. -/
theorem usizeToNat_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {n : UInt64}
    {out : Outcome (Nat × AllocView × ByteReader)} (h : USizeToNat E n V rd out) :
    NatResult E n.toNat V rd out := by
  simp only [USizeToNat] at h
  split at h
  · subst h; exact NatResult.of_box (by assumption)
  · exact h.2

/-- `lean_int64_to_int` returns the representation of `n`. -/
theorem int64ToInt_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {n : Int64}
    {out : Outcome (Nat × AllocView × ByteReader)} (h : Int64ToInt E n V rd out) :
    IntResult E n.toInt V rd out := by
  simp only [Int64ToInt] at h
  split at h
  · subst h; exact IntResult.of_box (by assumption)
  · exact h

/-- `lean_nat_succ` returns the representation of the successor. -/
theorem natSucc_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a n : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (ha : IsNat V.heap a n)
    (h : NatSucc E a V rd out) : NatResult E (n + 1) V rd out := by
  simp only [NatSucc] at h
  split at h
  · rename_i hs
    obtain ⟨s, -, u⟩ := ha.unbox_of_scalar hs
    have e : (UInt64.ofNat (unbox a + 1)).toNat = n + 1 := by
      simp only [SmallNat, Layout.maxSmallNat] at s
      rw [u, UInt64.toNat_ofNat']; omega
    rw [← e]; exact usizeToNat_result h
  · obtain ⟨m, hm, h⟩ := h
    rw [ha.unique hm]; exact h

/-- A small `Int`'s word sign-extends back to it. -/
theorem IsInt.scalarToInt {H : LeanHeap} {w : Nat} {i : Int} (h : IsInt H w i) (hw : IsScalar w) :
    SmallInt i ∧ _root_.LeanObjectModel.scalarToInt w = i := by
  have hs := h.isScalar_iff.mp hw
  refine ⟨hs, ?_⟩
  simp only [IsInt, hs, ite_true] at h
  subst h
  simp only [SmallInt, Layout.minSmallInt, Layout.maxSmallInt] at hs
  have hb := box_smallInt i
  simp only [LeanObjectModel.scalarToInt, unbox, hb]
  split <;> omega

/-- `lean_int_neg` returns the representation of the negation. -/
theorem intNeg_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a : Nat} {i : Int}
    {out : Outcome (Nat × AllocView × ByteReader)} (ha : IsInt V.heap a i)
    (h : IntNeg E a V rd out) : IntResult E (-i) V rd out := by
  simp only [IntNeg] at h
  split at h
  · rename_i hw
    obtain ⟨hs, e⟩ := ha.scalarToInt hw
    have he : (Int64.ofInt (-scalarToInt a)).toInt = -i := by
      rw [e]
      simp only [SmallInt, Layout.minSmallInt, Layout.maxSmallInt] at hs
      exact Int64.toInt_ofInt_of_le (by omega) (by omega)
    rw [← he]; exact int64ToInt_result h
  · obtain ⟨j, hj, h⟩ := h
    rw [ha.unique hj]; exact h

theorem two_mul_add_one_and (x y : Nat) : (2 * x + 1) &&& (2 * y + 1) = 2 * (x &&& y) + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero] <;> omega
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show (2 * x + 1) / 2 = x by omega, show (2 * y + 1) / 2 = y by omega,
      show (2 * (x &&& y) + 1) / 2 = x &&& y by omega, Nat.testBit_and]

theorem two_mul_add_one_or (x y : Nat) : (2 * x + 1) ||| (2 * y + 1) = 2 * (x ||| y) + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero] <;> omega
  | succ i =>
    rw [Nat.testBit_or, Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show (2 * x + 1) / 2 = x by omega, show (2 * y + 1) / 2 = y by omega,
      show (2 * (x ||| y) + 1) / 2 = x ||| y by omega, Nat.testBit_or]

theorem lt_two_pow_63_of_small {n : Nat} (h : SmallNat n) : n < 2 ^ 63 := by
  simp only [SmallNat, Layout.maxSmallNat] at h; omega

theorem smallNat_of_lt {n : Nat} (h : n < 2 ^ 63) : SmallNat n := by
  simp only [SmallNat, Layout.maxSmallNat]; omega

/-- `lean_nat_land` returns the representation of the bitwise and. -/
theorem natLand_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatLand E a1 a2 V rd out) : NatResult E (n1 &&& n2) V rd out := by
  simp only [NatLand] at h
  split at h
  · rename_i hs
    obtain ⟨s1, e1, -⟩ := h1.unbox_of_scalar hs.1
    obtain ⟨s2, e2, -⟩ := h2.unbox_of_scalar hs.2
    have hlt : n1 &&& n2 < 2 ^ 63 := Nat.and_lt_two_pow _ (lt_two_pow_63_of_small s2)
    have hw : a1 &&& a2 = box (n1 &&& n2) := by
      rw [e1, e2, two_mul_add_one_and, box_of_lt hlt]
    rw [h, hw]; exact NatResult.of_box (smallNat_of_lt hlt)
  · obtain ⟨m1, m2, e1, e2, h⟩ := h
    rw [h1.unique e1, h2.unique e2]; exact h

/-- `lean_nat_lor` returns the representation of the bitwise or. -/
theorem natLor_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatLor E a1 a2 V rd out) : NatResult E (n1 ||| n2) V rd out := by
  simp only [NatLor] at h
  split at h
  · rename_i hs
    obtain ⟨s1, e1, -⟩ := h1.unbox_of_scalar hs.1
    obtain ⟨s2, e2, -⟩ := h2.unbox_of_scalar hs.2
    have hlt : n1 ||| n2 < 2 ^ 63 :=
      Nat.or_lt_two_pow (lt_two_pow_63_of_small s1) (lt_two_pow_63_of_small s2)
    have hw : a1 ||| a2 = box (n1 ||| n2) := by
      rw [e1, e2, two_mul_add_one_or, box_of_lt hlt]
    rw [h, hw]; exact NatResult.of_box (smallNat_of_lt hlt)
  · obtain ⟨m1, m2, e1, e2, h⟩ := h
    rw [h1.unique e1, h2.unique e2]; exact h

/-- `lean_nat_lxor` returns the representation of the exclusive or. -/
theorem natLxor_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatLxor E a1 a2 V rd out) : NatResult E (n1 ^^^ n2) V rd out := by
  simp only [NatLxor] at h
  split at h
  · rename_i hs
    obtain ⟨s1, -, u1⟩ := h1.unbox_of_scalar hs.1
    obtain ⟨s2, -, u2⟩ := h2.unbox_of_scalar hs.2
    have hlt : n1 ^^^ n2 < 2 ^ 63 :=
      Nat.xor_lt_two_pow (lt_two_pow_63_of_small s1) (lt_two_pow_63_of_small s2)
    rw [h, u1, u2]; exact NatResult.of_box (smallNat_of_lt hlt)
  · obtain ⟨m1, m2, e1, e2, h⟩ := h
    rw [h1.unique e1, h2.unique e2]; exact h

/-- `lean_nat_shiftl`'s inline word shift is exact when it keeps every
bit. -/
theorem shlWord_eq {s1 s2 : Nat} (h : ((s1 <<< s2) % 2 ^ 64) >>> s2 = s1) :
    (s1 <<< s2) % 2 ^ 64 = s1 <<< s2 := by
  have hle : (s1 <<< s2) % 2 ^ 64 ≤ s1 <<< s2 := Nat.mod_le _ _
  rw [Nat.shiftRight_eq_div_pow] at h
  rw [Nat.shiftLeft_eq] at hle h ⊢
  have := Nat.div_mul_le_self ((s1 * 2 ^ s2) % 2 ^ 64) (2 ^ s2)
  rw [h] at this
  exact Nat.le_antisymm hle this

/-- `lean_nat_shiftl` returns the representation of `n1 <<< n2`, on its
domain: `lean_nat_big_shiftl`'s when it calls it. -/
theorem natShiftl_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatShiftl E a1 a2 V rd out) :
    NatResult E (n1 <<< n2) V rd out := by
  simp only [NatShiftl] at h
  split at h
  · rename_i hs
    obtain ⟨s, e1, u⟩ := h1.unbox_of_scalar hs.1
    have : n1 = 0 := by rw [← u]; exact hs.2
    subst this
    rw [h, e1, Nat.zero_shiftLeft]; exact NatResult.of_box s
  · split at h
    · rename_i _ hs
      obtain ⟨-, -, u1⟩ := h1.unbox_of_scalar hs.1
      obtain ⟨-, -, u2⟩ := h2.unbox_of_scalar hs.2.1
      have e := shlWord_eq hs.2.2.2.2
      have hsm := hs.2.2.2.1
      simp only [shlWord] at hsm
      rw [e, u1, u2] at hsm
      rw [h, shlWord, e, u1, u2]; exact NatResult.of_box hsm
    · obtain ⟨m1, m2, e1, e2, h⟩ := h
      rw [← h1.unique e1, ← h2.unique e2] at h
      split at h
      · rename_i hz; subst hz; rw [h, Nat.zero_shiftLeft]
        exact NatResult.of_box (by decide)
      · exact h

/-- A shift beyond `LEAN_MAX_SMALL_NAT` bits clears any `Nat`: a big one
has at most `8 * Big.maxBytes = 2 ^ 63` bits. -/
theorem IsNat.shiftRight_big {H : LeanHeap} {a n m : Nat} (h : IsNat H a n) (hm : ¬ SmallNat m) :
    n >>> m = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
  simp only [SmallNat, Layout.maxSmallNat] at hm
  have hle : 2 ^ 63 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hs : SmallNat n
  · exact Nat.lt_of_lt_of_le (lt_two_pow_63_of_small hs) hle
  · have hb := h.bytes_le hs
    have hd := digitCount_spec n
    simp only [Layout.bigMaxBytes] at hb
    exact Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) (by omega))

/-- `lean_nat_shiftr` returns the representation of `n1 >>> n2`. -/
theorem natShiftr_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatShiftr E a1 a2 V rd out) :
    NatResult E (n1 >>> n2) V rd out := by
  simp only [NatShiftr] at h
  split at h
  · rename_i hs
    obtain ⟨s1, -, u1⟩ := h1.unbox_of_scalar hs.1
    obtain ⟨-, -, u2⟩ := h2.unbox_of_scalar hs.2
    have e : (if unbox a2 < 64 then unbox a1 >>> unbox a2 else 0) = n1 >>> n2 := by
      rw [u1, u2]
      split
      · rfl
      · rename_i hge
        have := lt_two_pow_63_of_small s1
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le this
          (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [h, e]
    exact NatResult.of_box (smallNat_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
      (lt_two_pow_63_of_small s1)))
  · obtain ⟨m1, m2, e1, e2, h⟩ := h
    rw [← h1.unique e1, ← h2.unique e2] at h
    split at h
    · exact h
    · rename_i hs
      have hbig : ¬ SmallNat n2 := fun hn => hs ((IsNat.small hn).mp h2 ▸ box_isScalar n2)
      rw [h, h1.shiftRight_big hbig]; exact NatResult.of_box (by decide)

/-- `lean_nat_pow` returns the representation of `n1 ^ n2` on its
domain. -/
theorem natPow_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hok : PowOK n1 n2) (h : NatPow E a1 a2 V rd out) :
    NatResult E (n1 ^ n2) V rd out := by
  obtain ⟨m1, m2, e1, e2, h⟩ := h
  rw [← h1.unique e1, ← h2.unique e2] at h
  split at h
  · exact h
  · rename_i hgt
    have hle := hok.2 (by omega)
    have hpos : 0 < n2 := by simp only [uintMax] at hgt; omega
    have hpow : n1 ^ n2 = n1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
      · exact Nat.zero_pow hpos
      · exact Nat.one_pow _
    have hs : SmallNat n1 := by simp only [SmallNat, Layout.maxSmallNat]; omega
    rw [hpow, h, (IsNat.small hs).mp h1]; exact NatResult.of_box hs

/-- `lean_nat_gcd` returns the representation of the gcd. -/
theorem natGcd_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatGcd E a1 a2 V rd out) :
    NatResultFrom [a1, a2] E (Nat.gcd n1 n2) V rd out := by
  obtain ⟨m1, m2, e1, e2, h⟩ := h
  rw [← h1.unique e1, ← h2.unique e2] at h
  split at h
  · rename_i hs
    obtain ⟨s1, -, -⟩ := h1.unbox_of_scalar hs.1
    obtain ⟨s2, -, -⟩ := h2.unbox_of_scalar hs.2
    have hsg : SmallNat (Nat.gcd n1 n2) := by
      rcases Nat.eq_zero_or_pos n1 with h0 | h0
      · subst h0; simpa using s2
      · exact Nat.le_trans (Nat.gcd_le_left _ h0) s1
    subst h; simp [NatResultFrom, BigResult, hsg, ScratchOnly]
  · exact h

/-! ## Facts: the consequences for a caller -/

/-- `lean_nat_succ` is correct: the view stays consistent, the result
represents `n + 1`, the call produces only its result's reference and
changes no object. -/
theorem natSucc_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a n r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (ha : IsNat V.heap a n)
    (h : NatSucc E a V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n + 1) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n + 1) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natSucc_result ha h)

/-- `lean_int_neg` is correct. -/
theorem intNeg_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a r : Nat} {i : Int} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (ha : IsInt V.heap a i)
    (h : IntNeg E a V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsInt V'.heap r (-i) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallInt (-i) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  IntResult.facts hV hS (intNeg_result ha h)

/-- `lean_nat_land` is correct. -/
theorem natLand_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatLand E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 &&& n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 &&& n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natLand_result h1 h2 h)

/-- `lean_nat_lor` is correct. -/
theorem natLor_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatLor E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 ||| n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 ||| n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natLor_result h1 h2 h)

/-- `lean_nat_lxor` is correct. -/
theorem natLxor_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatLxor E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 ^^^ n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 ^^^ n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natLxor_result h1 h2 h)

/-- `lean_nat_shiftl` is correct. -/
theorem natShiftl_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatShiftl E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 <<< n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 <<< n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natShiftl_result h1 h2 h)

/-- `lean_nat_shiftr` is correct. -/
theorem natShiftr_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatShiftr E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 >>> n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 >>> n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natShiftr_result h1 h2 h)

/-- `lean_nat_pow` is correct on its domain. -/
theorem natPow_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hok : PowOK n1 n2) (h : NatPow E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 ^ n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 ^ n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natPow_result h1 h2 hok h)

/-- `lean_nat_gcd` is correct: the result represents the gcd, and every
object is unchanged but the argument the result may be (whose count
then has the result's reference). -/
theorem natGcd_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatGcd E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (Nat.gcd n1 n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0)
        (fun c => if SmallNat (Nat.gcd n1 n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → c ∉ [a1, a2] → V'.heap c = some o :=
  NatResultFrom.facts hV hS (natGcd_result h1 h2 h)

/-- A reader holds at most one C string at an address. -/
theorem CStrAt.unique {rd : ByteReader} {p : Nat} {bs bs' : List UInt8} (h : CStrAt A rd p bs)
    (h' : CStrAt A rd p bs') : bs = bs' := by
  obtain ⟨h1, n1, -⟩ := h
  obtain ⟨h2, n2, -⟩ := h'
  have at_ : ∀ (l : List UInt8), BytesAt rd p (l ++ [0]) → ∀ i (hi : i < l.length),
      rd (p + i) = some l[i] := fun l hl i hi => by
    have := hl i (by simp; omega)
    simpa [List.getElem_append_left hi] using this
  have end_ : ∀ (l : List UInt8), BytesAt rd p (l ++ [0]) → rd (p + l.length) = some 0 :=
    fun l hl => by simpa using hl l.length (by simp)
  have hlen : bs.length = bs'.length := by
    rcases Nat.lt_trichotomy bs.length bs'.length with hl | hl | hl
    · have e := (end_ bs h1).symm.trans (at_ bs' h2 _ hl)
      exact absurd (Option.some.inj e).symm (n2 _ (List.getElem_mem hl))
    · exact hl
    · have e := (end_ bs' h2).symm.trans (at_ bs h1 _ hl)
      exact absurd (Option.some.inj e).symm (n1 _ (List.getElem_mem hl))
  exact List.ext_getElem hlen fun i hi hi' =>
    Option.some.inj ((at_ bs h1 i hi).symm.trans (at_ bs' h2 i hi'))

/-- `lean_cstr_to_nat` is correct: the result represents the numeral's
value, the view stays consistent and no object changes. -/
theorem cstrToNat_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {p r : Nat} {bs : List UInt8} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (hp : CStrAt A rd p bs) (h : CstrToNat E p V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (decimalValue bs) ∧
      RCBalanced V.heap V'.heap (fun _ => 0)
        (fun c => if SmallNat (decimalValue bs) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  obtain ⟨bs', hp', h⟩ := h
  rw [hp'.unique hp] at h
  exact NatResult.facts hV hS h

/-- `lean_cstr_to_int` is correct. -/
theorem cstrToInt_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {p r : Nat} {bs : List UInt8} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (hp : CStrAt A rd p bs) (h : CstrToInt E p V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsInt V'.heap r (intDecimalValue bs) ∧
      RCBalanced V.heap V'.heap (fun _ => 0)
        (fun c => if SmallInt (intDecimalValue bs) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  obtain ⟨bs', hp', h⟩ := h
  rw [hp'.unique hp] at h
  exact IntResult.facts hV hS h

/-- A fresh object with no references, at count 1: the view stays
consistent, the call produces exactly its reference, and no other object
changes. -/
theorem NewObj.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {o : Obj} {r : Nat} (hrefs : o.2.refs = []) (hrc : o.1.rc = 1) (hV : V.WF A rd)
    (hS : RCSoundMT V.heap ext) (h : NewObj E o V rd r V' rd') :
    V'.WF A rd' ∧ V'.heap r = some o ∧ IsObjPtr r ∧ V.heap r = none ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (single r) ∧ ∀ c, c ≠ r → V'.heap c = V.heap c := by
  obtain ⟨hf, rd₁, hsc, hw, ho, rfl⟩ := h
  obtain ⟨hV', hnone⟩ := (hV.scratch hsc).addObj hf hw ho (by simp [hrefs])
  have hcl := hV.1.2.1
  have hptr : IsObjPtr r := by
    obtain ⟨hpos, -, ⟨hr0, hr8, hrlt⟩, -⟩ := hf
    exact ⟨hr0, hr8, by have _htl := A.top_le; (try simp only [addrSpace] at hrlt); omega⟩
  have hother : ∀ c, c ≠ r → (V.addObj r o).heap c = V.heap c :=
    fun c hc => by simp [AllocView.addObj, LeanHeap.set, hc]
  refine ⟨hV', by simp [AllocView.addObj, LeanHeap.set], hptr, hnone, ?_, hother⟩
  obtain ⟨S, hSup, -⟩ := hS.addFresh (o := o) hcl hnone hrefs
  have hrefl := rcBalanced_refl hSup fun _ _ _ => ⟨_, rfl, countStep_self _ fun _ _ _ _ => trivial⟩
  have hno : NoRefsTo (V.heap.set r o) r := by
    intro c oc hc hm
    simp only [LeanHeap.set] at hc; split at hc
    · cases hc; simp [hrefs] at hm
    · have := hcl c oc hc r hm; simp [LeanHeap.Live, hnone] at this
  have := rcBalanced_addFresh hnone hrefs hrc hrefl (by simp [LeanHeap.set]) hno rfl rfl
  simpa [AllocView.addObj] using this

/-- `lean_nat_big_to_decimal` is correct: the result is a fresh string
representing `Nat.repr n`, the view stays consistent, the call produces
only its result's reference and changes no object. -/
theorem natBigToDecimal_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a n r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (ha : IsNat V.heap a n) (h : NatBigToDecimal E a V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsString V'.heap r (Nat.repr n) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (single r) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  obtain ⟨m, hm, cap, -, h⟩ := h
  rw [← ha.unique hm] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := NewObj.facts (by simp [strObj, ObjBody.refs, ObjBody.fields])
    rfl hV hS h
  refine ⟨h1, ⟨h3, _, cap, h2, rfl⟩, h5, fun c o hc => ?_⟩
  have hcr : c ≠ r := fun e => by subst e; rw [h4] at hc; cases hc
  rw [h6 c hcr, hc]

/-! ## Non-vacuity -/

/-- A fresh object `o` written over a fresh block is a `NewObj` return,
when its bytes fill its extent. -/
theorem NewObj.of_write {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {r : Nat} {o : Obj}
    (hwf : o.WF) (henc : o.Encodable) (hlen : o.encode.length = o.extent)
    (hf : V.FreshBlock E o.extent r) :
    NewObj E o V rd r (V.addObj r o) (writeBytes rd r o.encode) := by
  have hw : WritesOnly rd (writeBytes rd r o.encode) r o.extent := by
    have := writeBytes_writesOnly rd r o.encode; rwa [hlen] at this
  exact ⟨hf, rd, fun _ h => absurd rfl h, hw,
    ObjAt.of_encode hf.2.2.1 hwf henc (writeBytes_bytesAt rd r o.encode), rfl⟩

theorem bigObj_wf (bytes : List UInt8) (cap : Nat) : (bigObj 1 cap bytes).WF ↔
    bytes.length ≤ cap := by
  simp [Obj.WF, bigObj, bigHdr, ObjHdr.elemSize, objectCsSz, Layout.linearMarkMask,
    Layout.tagScalarArray, Layout.intMin, Layout.intMax, ObjBody.fields, Nat.mod_one]

/-- The big number `bytes` at capacity `bytes.length` fills its extent. -/
theorem bigObj_encode_length (bytes : List UInt8) :
    (bigObj 1 bytes.length bytes).encode.length = (bigObj 1 bytes.length bytes).extent := by
  simp [bigObj, bigHdr, Obj.encode, Obj.extent, hdrBytes_length, ObjHdr.elemSize,
    Layout.linearMarkMask, Layout.sarrayDataOff]
  omega

/-- A fresh object written over a fresh block keeps a consistent view
consistent, and lives at a pointer. -/
theorem NewObj.wf {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {o : Obj} {r : Nat}
    (hrefs : o.2.refs = []) (hV : V.WF A rd) (h : NewObj E o V rd r V' rd') :
    V'.WF A rd' ∧ V'.heap r = some o ∧ IsObjPtr r := by
  obtain ⟨hf, rd₁, hsc, hw, ho, rfl⟩ := h
  obtain ⟨hV', -⟩ := (hV.scratch hsc).addObj hf hw ho (by simp [hrefs])
  obtain ⟨hpos, -, ⟨hr0, hr8, hrlt⟩, -⟩ := hf
  exact ⟨hV', by simp [AllocView.addObj, LeanHeap.set], hr0, hr8,
    by have _htl := A.top_le; (try simp only [addrSpace] at hrlt); omega⟩

/-- Every big `Nat` within `BigNat`'s bound is a return of `NatResult`
wherever the allocator has a fresh block for it, and the return
represents it in a consistent view. -/
theorem NatResult.satisfiable {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {n r : Nat}
    (hV : V.WF A rd) (hbig : ¬ SmallNat n) (hb : 8 * digitCount n ≤ Layout.bigMaxBytes)
    (hf : V.FreshBlock E (bigObj 1 (bigNatBytes n).length (bigNatBytes n)).extent r) :
    ∃ V' rd', NatResult E n V rd (.ok (r, V', rd')) ∧ V'.WF A rd' ∧ IsNat V'.heap r n := by
  have hn := NewObj.of_write (rd := rd) ((bigObj_wf _ _).mpr (Nat.le_refl _)) trivial
    (bigObj_encode_length _) hf
  obtain ⟨h1, h2, h3⟩ := hn.wf (by simp [bigObj, ObjBody.refs, ObjBody.fields]) hV
  have hl : (bigNatBytes n).length ≤ Layout.bigMaxBytes + 1 := by
    simp only [bigNatBytes_length]; omega
  refine ⟨_, _, ?_, h1, (IsNat.big hbig).mpr (IsBigNum.ofHeap h3 h2 (by decide) hl)⟩
  simp only [NatResultFrom, BigResult, hbig, ite_false]
  obtain ⟨hf, rd₁, hsc, hw, ho, e⟩ := hn
  exact .inl ⟨hl, 1, _, by decide, hf, rd₁, hsc, hw, ho, e⟩

/-- Every big `Int` within `BigNat`'s bound is a return of `IntResult`
likewise. -/
theorem IntResult.satisfiable {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {i : Int} {r : Nat}
    (hV : V.WF A rd) (hbig : ¬ SmallInt i) (hb : 8 * digitCount i.natAbs ≤ Layout.bigMaxBytes)
    (hf : V.FreshBlock E (bigObj 1 (bigIntBytes i).length (bigIntBytes i)).extent r) :
    ∃ V' rd', IntResult E i V rd (.ok (r, V', rd')) ∧ V'.WF A rd' ∧ IsInt V'.heap r i := by
  have hn := NewObj.of_write (rd := rd) ((bigObj_wf _ _).mpr (Nat.le_refl _)) trivial
    (bigObj_encode_length _) hf
  obtain ⟨h1, h2, h3⟩ := hn.wf (by simp [bigObj, ObjBody.refs, ObjBody.fields]) hV
  have hl : (bigIntBytes i).length ≤ Layout.bigMaxBytes + 1 := by
    simp only [bigIntBytes, List.length_append, bigNatBytes_length, Layout.bigMaxBytes] at hb ⊢
    split <;> simp <;> omega
  refine ⟨_, _, ?_, h1, ?_⟩
  · simp only [IntResultFrom, BigResult, hbig, ite_false]
    obtain ⟨hf, rd₁, hsc, hw, ho, e⟩ := hn
    exact .inl ⟨hl, 1, _, by decide, hf, rd₁, hsc, hw, ho, e⟩
  · simp only [IsInt, hbig, ite_false]; exact IsBigNum.ofHeap h3 h2 (by decide) hl

theorem string_length_le_utf8ByteSize (s : String) : s.length ≤ s.utf8ByteSize :=
  String.push_induction s (fun s => s.length ≤ s.utf8ByteSize) (by simp) fun b c h => by
    simp only [String.length_push, String.utf8ByteSize_push]
    have := Char.utf8Size_pos c; omega

/-- The string object of `s` at capacity `s.utf8ByteSize + 1`, as
`lean_mk_string_unchecked` sizes it, fills its extent and is
well-formed. -/
theorem strObj_wf (s : String) : (strObj (s.utf8ByteSize + 1) s).WF ∧
    (strObj (s.utf8ByteSize + 1) s).encode.length = (strObj (s.utf8ByteSize + 1) s).extent := by
  have hlen : s.length ≤ s.utf8ByteSize := string_length_le_utf8ByteSize s
  refine ⟨?_, ?_⟩
  · simp [Obj.WF, strObj, objectCsSz, Layout.tagString, Layout.intMin, Layout.intMax,
      ObjBody.fields, hlen]
  · simp [strObj, Obj.encode, Obj.extent, hdrBytes_length, Layout.stringDataOff]
    omega

/-- `lean_nat_big_to_decimal`'s contract has a return for every big `Nat`
wherever the allocator has a fresh block for its string, and the return
represents `Nat.repr n` in a consistent view. -/
theorem natBigToDecimal_satisfiable {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a n r : Nat}
    (hV : V.WF A rd) (ha : IsNat V.heap a n) (hpre : NatBigToDecimalPre a V)
    (hf : V.FreshBlock E (strObj ((Nat.repr n).utf8ByteSize + 1) (Nat.repr n)).extent r) :
    NatBigToDecimalPre a V ∧ ∃ V' rd', NatBigToDecimal E a V rd (.ok (r, V', rd')) ∧ V'.WF A rd' ∧
      IsString V'.heap r (Nat.repr n) := by
  obtain ⟨hwf, hlen⟩ := strObj_wf (Nat.repr n)
  have hn := NewObj.of_write (rd := rd) hwf trivial hlen hf
  obtain ⟨h1, h2, h3⟩ := hn.wf (by simp [strObj, ObjBody.refs, ObjBody.fields]) hV
  exact ⟨hpre, _, _, ⟨n, ha, _, Nat.le_refl _, hn⟩, h1, h3, _, _, h2, rfl⟩

/-- `lean_cstr_to_nat`'s domain is not empty: the C string "1", in any
profile that holds it. -/
theorem cstrToNat_dom (hA : 0x1002 ≤ A.top) :
    CstrToNatPre A 0x1000 (fun x => if x = 0x1000 then some 49 else if x = 0x1001 then some 0 else none) :=
  ⟨[49], ⟨by decide, by decide, by decide, hA⟩, by decide, by decide⟩

/-- `lean_cstr_to_int`'s domain is not empty: the C string "-1", in any
profile that holds it. -/
theorem cstrToInt_dom (hA : 0x1003 ≤ A.top) :
    CstrToIntPre A 0x1000 (fun x => if x = 0x1000 then some 45 else if x = 0x1001 then some 49
      else if x = 0x1002 then some 0 else none) :=
  ⟨[45, 49], ⟨by decide, by decide, by decide, hA⟩, by decide, by decide⟩

end LeanObjectModel
