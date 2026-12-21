/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigNumOps

/-!
# The remaining big-number entry points (milestone 5)

The contracts of the big-number functions `LeanObjectModel.BigNum` and
`LeanObjectModel.BigNumOps` do not cover, for the pinned runtime
(v4.38.0-rc1), in their style: domains limited by `TempSafe` where an
export takes temporary references, results fresh (`NewBig`) or boxed,
an abort wherever the runtime may run out of memory, and every other
runtime failure outside the domain.
- `lean_nat_overflow_mul` and the inline `lean_nat_mul` that calls it;
- `lean_nat_big_div_exact`, `lean_int_big_div_exact` and the inline
  `lean_nat_div_exact`, `lean_int_div_exact`;
- `lean_nat_powmod`;
- `lean_nat_log2`, `lean_nat_trailing_zeros`, `lean_int_trailing_zeros`,
  `lean_nat_size_in_bytes`, `lean_nat_big_hash` and the inline
  `lean_nat_hash`;
- `lean_int_big_nonneg` and the inline `lean_int_dec_nonneg`;
- `lean_big_size_t_to_int`, `lean_big_int_to_int` and the inline
  `lean_nat_to_int`, `lean_int_to_int`;
- `lean_big_int_to_nat` and the inline `lean_int_to_nat`, which consume
  their argument;
- `lean_decode_decimal_lit`, which `Lean.Syntax.decodeNatLitVal?`
  (Init/Meta/Defs.lean:997) reaches through `@[extern]` although
  `lean.h` does not declare it; it consumes its string.

Line numbers are those of `Init/Data/Nat/BigRuntime.lean`,
`Init/Data/Nat/Big/*.lean`, `src/runtime/object.cpp` and `lean.h` at
v4.38.0-rc1.

Which results may be an argument: only those of the conversions that
consume it. `lean_nat_to_int` returns a big `Nat` as it is (a
non-negative big `Int` has the same bytes, `bigIntBytes`), and
`lean_big_int_to_nat` a non-negative big `Int` that is not a small
`Nat`. `lean_nat_powmod`'s result is `powModLoop`'s accumulator
(Div.lean:323-340), which is `ofUInt64 1` or a remainder of a fresh
product (`mul` always writes a fresh buffer, Mul.lean:74-78, 196-), so
fresh; a modulus of 0 is `lean_nat_pow`'s answer (`NatPow`).

The queries (`lean_nat_log2`, `lean_nat_trailing_zeros`,
`lean_int_trailing_zeros`, `lean_nat_size_in_bytes`, `lean_nat_big_hash`,
`lean_int_big_nonneg`) allocate nothing, take no reference and never
abort: they read the operand's bytes, and their `Nat` results are small
(`lean_usize_to_nat` of a count below `2 ^ 63`).

The theorems: each contract's return represents the mathematical value
(`natMul_correct`, `natOverflowMul_correct`, `natDivExact_correct`,
`intDivExact_correct`, `natPowMod_correct`, `natLog2_correct`,
`natTrailingZeros_correct`, `intTrailingZeros_correct`, `natHash_correct`,
`intDecNonneg_correct`, `natToInt_correct`, `intToInt_correct`,
`bigIntToNat_correct`, `intToNat_correct`, `decodeDecimalLit_correct`)
and keeps the view consistent; and the domains are non-vacuous
(`natInlinePre_dom`, `natReadPre_dom`, `natPowModPre_dom`; for the owned conversions,
`bigIntToNatPre_dom` and `decodeDecimalLitPre_dom` in
`tests/LeanObjectModelTests/BigNum.lean`, on one-object views whose
counts are sound).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Multiplication -/

/-- `lean_nat_overflow_mul(a1, a2)` (BigRuntime.lean:492-493,
`NumRepr.natOverflowMul`): the product of two `size_t`s as a `Nat`,
through `Big.mul` of their `BigNat`s (temporaries), so it may abort for
any arguments. `lean.h` calls it when the word product of two tagged
scalars overflows the small range. -/
def NatOverflowMul (E : RuntimeEnv A) (n1 n2 : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  NatResult E (n1.toNat * n2.toNat) V rd out

/-- The word `lean_nat_mul` computes for two tagged scalars,
`n1 * n2` in a 64-bit `size_t`. -/
def mulWord (a1 a2 : Nat) : Nat := (unbox a1 * unbox a2) % 2 ^ 64

/-- The domain of the inline `lean_nat_mul` and `lean_nat_div_exact`: two
`Nat`s, with `TempSafe` counts unless both are tagged scalars (the
`lean_nat_big_*` call then takes temporary references, `NatBigPre`). -/
def NatInlinePre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2) ∧
    (¬ (IsScalar a1 ∧ IsScalar a2) → TempSafe V.heap a1 ∧ TempSafe V.heap a2)

/-- The domain of the inline `lean_int_div_exact`: two `Int`s, with
`TempSafe` counts unless both are tagged scalars (`IntBigPre`). -/
def IntInlinePre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ i1 i2, IsInt V.heap a1 i1 ∧ IsInt V.heap a2 i2) ∧
    (¬ (IsScalar a1 ∧ IsScalar a2) → TempSafe V.heap a1 ∧ TempSafe V.heap a2)

/-- `lean_nat_mul(a1, a2)` (lean.h:1916-1930, inline): for two tagged
scalars, `a1` itself when its payload is 0; `lean_box` of the word
product when it is small and did not wrap (`r / n1 == n2`); else
`lean_nat_overflow_mul`. Otherwise `lean_nat_big_mul`. Its domain is
`NatInlinePre`. -/
def NatMul (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then
    if unbox a1 = 0 then out = .ok (a1, V, rd)
    else if mulWord a1 a2 ≤ Layout.maxSmallNat ∧ mulWord a1 a2 / unbox a1 = unbox a2 then
      out = .ok (box (mulWord a1 a2), V, rd)
    else NatOverflowMul E (UInt64.ofNat (unbox a1)) (UInt64.ofNat (unbox a2)) V rd out
  else NatBigMul E a1 a2 V rd out

/-! ## Exact divisions -/

/-- `lean_nat_big_div_exact(a1, a2)` (BigRuntime.lean:498-499): the export
is `lean_nat_big_div`'s code; the divisibility `lean.h` states
("assumes that a1 % a2 = 0") is not used, so the quotient rounds down
for any arguments. Its domain is `NatBigPre`. -/
abbrev NatBigDivExact (E : RuntimeEnv A) := NatBigDiv E

/-- `lean_nat_div_exact(a1, a2)` (lean.h:1945-1957, inline), the
implementation of `Nat.divExact`: for two tagged scalars `lean_box` of
the word quotient, 0 for a zero divisor; else `lean_nat_big_div_exact`.
Its domain is `NatInlinePre`. -/
def NatDivExact (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then
    out = .ok (box (if unbox a2 = 0 then 0 else unbox a1 / unbox a2), V, rd)
  else NatBigDivExact E a1 a2 V rd out

/-- `lean_int_big_div_exact(a1, a2)` (BigRuntime.lean:570-571): the
export is `lean_int_big_div`'s code, division rounding toward zero
(`Int.tdiv`), for any arguments; for the divisible ones `Int.divExact`
is given, it is also `Int.ediv`'s quotient. Its domain is `IntBigPre`. -/
abbrev IntBigDivExact (E : RuntimeEnv A) := IntBigDiv E

/-- `lean_int_div_exact(a1, a2)` (lean.h:2216-2237, inline) on the 64-bit
target: for two tagged scalars `lean_box(0)` for a zero divisor, else
`lean_int64_to_int` of the 64-bit quotient (C's `/` rounds toward zero);
else `lean_int_big_div_exact`. Its domain is `IntInlinePre`. -/
def IntDivExact (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then
    if scalarToInt a2 = 0 then out = .ok (box 0, V, rd)
    else Int64ToInt E (Int64.ofInt ((scalarToInt a1).tdiv (scalarToInt a2))) V rd out
  else IntBigDivExact E a1 a2 V rd out

/-! ## Modular powers -/

/-- The domain of `lean_nat_powmod(a1, a2, a3)`: the three represent
`Nat`s; for a modulus of 0 `lean_nat_pow`'s (`PowOK`, as
`NumRepr.natPowMod`, BigRuntime.lean:310-313, answers it by `natPow`,
which panics on the others); and, unless the modulus is 1 (answered
`lean_box(0)` before either other argument is touched), `TempSafe`
counts. -/
def NatPowModPre (a1 a2 a3 : Nat) (V : AllocView) : Prop :=
  ∃ n1 n2 n3, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧ IsNat V.heap a3 n3 ∧
    (n3 = 0 → PowOK n1 n2) ∧
    (n3 ≠ 1 → TempSafe V.heap a1 ∧ TempSafe V.heap a2 ∧ TempSafe V.heap a3)

/-- `lean_nat_powmod(a1, a2, a3)` (BigRuntime.lean:531-532,
`NumRepr.natPowMod`, 310-313, `Big.powMod`, Div.lean:323-340), the
implementation of `Nat.powMod`, on any `Nat`s: for a modulus of 0
`lean_nat_pow(a1, a2)`; for a modulus of 1 `lean_box(0)`, before any
allocation; otherwise `a1 ^ a2 % a3`, fresh. -/
def NatPowMod (E : RuntimeEnv A) (a1 a2 a3 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2 n3, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧ IsNat V.heap a3 n3 ∧
    if n3 = 0 then NatPow E a1 a2 V rd out
    else if n3 = 1 then out = .ok (box 0, V, rd)
    else NatResult E (n1 ^ n2 % n3) V rd out

/-! ## Queries -/

/-- The domain of a query: the argument represents a `Nat`. The queries
take no reference to it. -/
def NatReadPre (a : Nat) (V : AllocView) : Prop := ∃ n, IsNat V.heap a n

/-- The domain of an `Int` query. -/
def IntReadPre (a : Nat) (V : AllocView) : Prop := ∃ i, IsInt V.heap a i

/-- `lean_nat_log2(a)` (BigRuntime.lean:537-538, `NumRepr.natLog2`,
319-320, `Big.log2`, Basic.lean:604-611), the implementation of
`Nat.log2`, on any `Nat`: `lean_box` of `⌊log₂ a⌋` (0 for 0), with no
allocation and no write. -/
def NatLog2 (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n, IsNat V.heap a n ∧ out = .ok (box (Nat.log2 n), V, rd)

/-- `lean_nat_trailing_zeros(a)` (BigRuntime.lean:543-544,
`NumRepr.natTrailingZeros`, 327-329), the implementation of
`Nat.trailingZeros`: `lean_box` of the number of zero bits below the
lowest set bit (0 for 0), with no allocation and no write. -/
def NatTrailingZeros (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n, IsNat V.heap a n ∧ out = .ok (box (Nat.trailingZeros n), V, rd)

/-- `lean_int_trailing_zeros(a)` (BigRuntime.lean:546-547,
`NumRepr.intTrailingZeros`, 331-336), the implementation of
`Int.trailingZeros`: the magnitude's trailing zeros, which are the two's
complement word's for a tagged scalar, with no allocation and no write. -/
def IntTrailingZeros (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ i, IsInt V.heap a i ∧ out = .ok (box (Int.trailingZeros i), V, rd)

/-- The size `lean_nat_size_in_bytes` gives `n`: 8 for a small one, else
eight bytes per 64-bit digit. -/
def natSizeBytes (n : Nat) : UInt64 := if SmallNat n then 8 else UInt64.ofNat (8 * digitCount n)

/-- `lean_nat_size_in_bytes(a)` (BigRuntime.lean:540-541,
`NumRepr.natSizeInBytes`, 322-325), which the kernel's size limits read:
8 for a tagged scalar on the 64-bit target, else the `ByteArray`'s size,
eight bytes per 64-bit digit; no allocation, no write. -/
def NatSizeInBytes (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (UInt64 × AllocView × ByteReader)) : Prop :=
  ∃ n, IsNat V.heap a n ∧ out = .ok (natSizeBytes n, V, rd)

/-- `lean_uint64_mix_hash(h, k)` (lean.h:2608-2617), transcribed. -/
def mixHash64 (h k : UInt64) : UInt64 :=
  let m : UInt64 := 0xc6a4a7935bd1e995
  let k := k * m
  let k := k ^^^ (k >>> 47)
  let k := k ^^^ m
  (h ^^^ k) * m

/-- The 64-bit digits of `n`, least significant first, as many as
`bigNatBytes n` holds. -/
def bigDigits (n : Nat) : List UInt64 :=
  (List.range (digitCount n)).map fun i => UInt64.ofNat (n / 2 ^ (64 * i))

/-- The hash `lean_nat_big_hash` computes of a big `Nat` (object.cpp:
1478-1502): the digits `w₀, …, wₖ` folded as `mix(… mix(w₀, w₁) …, wₖ)`.
(The runtime trims the top digit's zero bytes and reads the rest as a
zero-padded partial word, which is the same digit.) -/
def bigHash (n : Nat) : UInt64 :=
  match bigDigits n with
  | [] => 0
  | d :: ds => ds.foldl mixHash64 d

/-- `lean_nat_big_hash`'s domain: a big `Nat` (on a tagged scalar it
would read through the word as a pointer). It takes no reference. -/
def NatBigHashPre (a : Nat) (V : AllocView) : Prop := NatReadPre a V ∧ ¬ IsScalar a

/-- `lean_nat_big_hash(a)` (object.cpp:1478-1502, C): `bigHash` of the
value, with no allocation and no write. -/
def NatBigHash (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (UInt64 × AllocView × ByteReader)) : Prop :=
  ∃ n, IsNat V.heap a n ∧ out = .ok (bigHash n, V, rd)

/-- The hash of a `Nat` that `lean_nat_hash` returns. -/
def natHash (n : Nat) : UInt64 := if SmallNat n then UInt64.ofNat n else bigHash n

/-- `lean_nat_hash(a)` (lean.h:2053, inline), the implementation of
`Lean.Literal.natHash` (Lean/Expr.lean:30-35): a tagged scalar's
payload, else `lean_nat_big_hash`. -/
def NatHash (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (UInt64 × AllocView × ByteReader)) : Prop :=
  if IsScalar a then out = .ok (UInt64.ofNat (unbox a), V, rd) else NatBigHash a V rd out

/-- `lean_int_big_nonneg(a)` (BigRuntime.lean:593-594, `NumRepr.intNonneg`,
369-371): whether the value is non-negative, read from the size's sign
byte for a big `Int` and from the word for a tagged scalar (the export
accepts both); no allocation, no write. -/
def IntBigNonneg (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Bool × AllocView × ByteReader)) : Prop :=
  ∃ i, IsInt V.heap a i ∧ out = .ok (decide (0 ≤ i), V, rd)

/-- `lean_int_dec_nonneg(a)` (lean.h:2392-2397, inline), the
implementation of `Int.decNonneg`: a tagged scalar's sign, else
`lean_int_big_nonneg`. -/
def IntDecNonneg (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Bool × AllocView × ByteReader)) : Prop :=
  if IsScalar a then out = .ok (decide (0 ≤ scalarToInt a), V, rd) else IntBigNonneg a V rd out

/-! ## Conversions to `Int` -/

/-- `lean_big_size_t_to_int(n)` (BigRuntime.lean:456-457,
`NumRepr.usizeToInt`): `ofIntMag false (ofUInt64 n)`, which builds the
`BigNat` first, so it may abort for any `n`; a small value is boxed. -/
def BigSizeTToInt (E : RuntimeEnv A) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  IntResult E n.toNat V rd out

/-- `lean_big_int_to_int(n)` (object.cpp:1508-1510, through
`lean_bignum_big_int_to_int`, BigRuntime.lean:462-463,
`bigInt64ToInt`): the `Int` of a C `int`, built as
`lean_big_int64_to_int`'s, so it may abort for any `n`. `lean.h` calls
it only on a 32-bit target. -/
def BigIntToInt (E : RuntimeEnv A) (n : Int32) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  IntResult E n.toInt V rd out

/-- `lean_int_to_int(n)` (lean.h:2109-2116, inline) on the 64-bit target:
`lean_box((unsigned)n)`, with no call. -/
def IntToInt (n : Int32) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  out = .ok (box (n.toInt % 2 ^ 32).toNat, V, rd)

/-- `lean_nat_to_int(a)`'s domain: `a` represents a `Nat`, and when it is
an object the invocation owns the reference the result takes over
(`OwnsRef`): the call returns it with no increment. -/
def NatToIntPre (ext own : Nat → Nat) (a : Nat) (V : AllocView) : Prop :=
  (∃ n, IsNat V.heap a n) ∧ (¬ IsScalar a → OwnsRef V ext own a)

/-- `lean_nat_to_int(a)` (lean.h:2141-2151, inline), the implementation
of `Int.ofNat`, which consumes `a`: a tagged scalar whose payload is at
most `LEAN_MAX_SMALL_INT` itself; a larger tagged scalar
`lean_big_size_t_to_int` of the payload (nothing to drop); a big `Nat`
itself, the owned reference passing to the result (`NatToIntPre`). -/
def NatToInt (E : RuntimeEnv A) (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a then
    if unbox a ≤ Layout.maxSmallInt then out = .ok (a, V, rd)
    else BigSizeTToInt E (UInt64.ofNat (unbox a)) V rd out
  else out = .ok (a, V, rd)

/-! ## Conversions to `Nat` -/

/-- `lean_big_int_to_nat(a)`'s domain: `a` is a big non-negative `Int`
(`lean.h` asserts that the value is non-negative; the export reads a
negative one's magnitude, and a tagged scalar's word as a pointer), and
the invocation owns its reference (`OwnsRef`), with `DropPre` for a value
that is a small `Nat`, the one path that drops it. -/
def BigIntToNatPre (ext own : Nat → Nat) (a : Nat) (V : AllocView) : Prop :=
  (∃ i, IsInt V.heap a i ∧ 0 ≤ i ∧ (SmallNat i.toNat → DropPre ext own a V)) ∧ ¬ IsScalar a ∧
    OwnsRef V ext own a

/-- `lean_big_int_to_nat(a)` (BigRuntime.lean:551-552, `NumRepr.intToNat`,
341-342), which consumes `a`: for a value that is a small `Nat`,
`lean_dec(a)` and its box; otherwise `a` itself (a non-negative `Int`'s
bytes are its `Nat`'s), its reference passing to the result. No
allocation, no abort. -/
def BigIntToNat (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ i, IsInt V.heap a i ∧
    if SmallNat i.toNat then ∃ V' rd', out = .ok (box i.toNat, V', rd') ∧ DecRef a V rd (.ok (V', rd'))
    else out = .ok (a, V, rd)

/-- `lean_int_to_nat(a)` (lean.h:2368-2375, inline), which consumes a
non-negative `a`: a tagged scalar itself, else `lean_big_int_to_nat`. -/
def IntToNat (a : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a then out = .ok (a, V, rd) else BigIntToNat a V rd out

/-! ## Decimal literals -/

/-- The byte `_`. -/
def underscore : UInt8 := 95

/-- The value `lean_decode_decimal_lit` gives the bytes of a string
(`scanDigits` with `strict = false`, BigRuntime.lean:116-125): `none`
unless every byte is a decimal digit or `_`, else the value of the
digits, the `_` dropped (`some 0` for none). -/
def decimalLitValue (bs : List UInt8) : Option Nat :=
  if bs.all fun c => decide (IsDigit c) || c == underscore then
    some (decimalValue (bs.filter (· != underscore)))
  else none

/-- `lean_decode_decimal_lit(s)`'s domain: `s` represents a `String`
whose byte count is a small `Nat` (`lean_string_utf8_byte_size` boxes
`m_size - 1` as it is, so a larger count would wrap and the scan stop
early), the invocation owns the reference the call drops (`DropPre`),
and the digits' buffer (`lean_mk_empty_byte_array` of the digit count) is
within `lean_alloc_sarray`'s checked arithmetic. -/
def DecodeDecimalLitPre (ext own : Nat → Nat) (s : Nat) (V : AllocView) : Prop :=
  (∃ str, IsString V.heap s str ∧ SmallNat str.utf8ByteSize ∧
    Layout.sarrayDataOff + str.utf8ByteSize < 2 ^ 64) ∧ DropPre ext own s V

/-- `lean_decode_decimal_lit(s)` (BigRuntime.lean:475-476,
`NumRepr.decodeDecimalLit`, 245-246, `digitsToNat`, 222-232), which
consumes `s`. `scanDigits` reads the bytes in place; for `none` it
allocates nothing, and the call drops `s` (`lean_dec_ref`) and returns
`lean_box(0)`, writing nothing else. Otherwise its `some (cnt, v)` cell, reused for the
result, is a fresh constructor `some w` (tag 1, one field) whose field
`w` is the value, boxed or a fresh big number, which may be allocated
after the drop (`Big.ofUInt64` for at most 19 digits, `Big.ofDigitsDC`
after the digits are collected into a temporary for more); so the
contract takes the drop first and the result's blocks fresh after it.
The pair, its boxed `UInt64` and the digits' buffer are temporaries. An
abort (out of memory, or `Res.oom`) only when the bytes are a literal. -/
def DecodeDecimalLit (E : RuntimeEnv A) (s : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => ∃ str, IsString V.heap s str ∧ (decimalLitValue str.toUTF8.data.toList).isSome
  | .ok (r, V', rd') => ∃ str, IsString V.heap s str ∧
      match decimalLitValue str.toUTF8.data.toList with
      | none => r = box 0 ∧ DecRef s V rd (.ok (V', rd'))
      | some n => ∃ rd₀ V₁ rd₁, ScratchOnly E V rd rd₀ ∧ DecRef s V rd₀ (.ok (V₁, rd₁)) ∧
          ∃ w V₂ rd₂, NatResult E n V₁ rd₁ (.ok (w, V₂, rd₂)) ∧
            NewObj E (ctorObj 1 [w]) V₂ rd₂ r V' rd'

/-! ## Facts -/

theorem mulWord_eq {a1 a2 : Nat} (h : mulWord a1 a2 / unbox a1 = unbox a2) :
    mulWord a1 a2 = unbox a1 * unbox a2 := by
  have h1 : mulWord a1 a2 ≤ unbox a1 * unbox a2 := Nat.mod_le _ _
  have h2 : unbox a2 * unbox a1 ≤ mulWord a1 a2 := by
    have := Nat.div_mul_le_self (mulWord a1 a2) (unbox a1)
    rwa [h] at this
  rw [Nat.mul_comm] at h2
  omega

/-- `lean_nat_mul` returns the representation of the product. -/
theorem natMul_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatMul E a1 a2 V rd out) : NatResult E (n1 * n2) V rd out := by
  simp only [NatMul] at h
  split at h
  · rename_i hsc
    obtain ⟨s1, b1, u1⟩ := h1.unbox_of_scalar hsc.1
    obtain ⟨s2, -, u2⟩ := h2.unbox_of_scalar hsc.2
    have l1 := lt_two_pow_63_of_small s1
    have l2 := lt_two_pow_63_of_small s2
    split at h
    · rename_i h0
      subst h
      have hn : n1 = 0 := by omega
      subst hn
      rw [Nat.zero_mul, show a1 = box 0 by rw [b1]; rfl]
      exact NatResult.of_box (by decide)
    · rename_i h0
      split at h
      · rename_i hw
        subst h
        have e := mulWord_eq hw.2
        rw [e, u1, u2] at hw ⊢
        exact NatResult.of_box hw.1
      · have e1 : (UInt64.ofNat (unbox a1)).toNat = n1 := by
          rw [UInt64.toNat_ofNat', u1]; omega
        have e2 : (UInt64.ofNat (unbox a2)).toNat = n2 := by
          rw [UInt64.toNat_ofNat', u2]; omega
        simp only [NatOverflowMul, e1, e2] at h
        exact h
  · obtain ⟨m1, m2, e1, e2, hr⟩ := h
    rw [h1.unique e1, h2.unique e2]; exact hr

/-- `lean_nat_mul` is correct: the view stays consistent, the result
represents the product, the call produces only its result's reference
and changes no object. -/
theorem natMul_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatMul E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 * n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 * n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natMul_result h1 h2 h)

/-- `lean_nat_overflow_mul` is correct. -/
theorem natOverflowMul_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {n1 n2 : UInt64} {r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h : NatOverflowMul E n1 n2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1.toNat * n2.toNat) ∧
      RCBalanced V.heap V'.heap (fun _ => 0)
        (fun c => if SmallNat (n1.toNat * n2.toNat) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS h

/-- `lean_nat_div_exact` returns the representation of the quotient. -/
theorem natDivExact_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatDivExact E a1 a2 V rd out) : NatResult E (n1 / n2) V rd out := by
  simp only [NatDivExact] at h
  split at h
  · rename_i hsc
    obtain ⟨s1, -, u1⟩ := h1.unbox_of_scalar hsc.1
    obtain ⟨s2, -, u2⟩ := h2.unbox_of_scalar hsc.2
    subst h
    have e : (if unbox a2 = 0 then 0 else unbox a1 / unbox a2) = n1 / n2 := by
      rw [u1, u2]; split <;> simp_all
    rw [e]
    exact NatResult.of_box (smallNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_two_pow_63_of_small s1)))
  · obtain ⟨m1, m2, e1, e2, hr⟩ := h
    rw [← h1.unique e1, ← h2.unique e2] at hr
    split at hr
    · rename_i hz; subst hz; subst hr; rw [Nat.div_zero]; exact NatResult.of_box (by decide)
    · exact hr

/-- `lean_nat_div_exact` is correct. -/
theorem natDivExact_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h1 : IsNat V.heap a1 n1) (h2 : IsNat V.heap a2 n2)
    (h : NatDivExact E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 / n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 / n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o :=
  NatResult.facts hV hS (natDivExact_result h1 h2 h)

theorem tdiv_natAbs_le (a b : Int) : (a.tdiv b).natAbs ≤ a.natAbs := by
  rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _

/-- `lean_int_div_exact` returns the representation of the quotient
rounded toward zero. -/
theorem intDivExact_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 : Nat}
    {i1 i2 : Int} {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsInt V.heap a1 i1)
    (h2 : IsInt V.heap a2 i2) (h : IntDivExact E a1 a2 V rd out) :
    IntResult E (i1.tdiv i2) V rd out := by
  simp only [IntDivExact] at h
  split at h
  · rename_i hsc
    obtain ⟨s1, e1⟩ := h1.scalarToInt hsc.1
    obtain ⟨-, e2⟩ := h2.scalarToInt hsc.2
    rw [e1, e2] at h
    split at h
    · rename_i hz; subst hz; subst h
      rw [Int.tdiv_zero]; exact IntResult.of_box (by decide)
    · have hb := tdiv_natAbs_le i1 i2
      simp only [SmallInt, Layout.minSmallInt, Layout.maxSmallInt] at s1
      have he : (Int64.ofInt (i1.tdiv i2)).toInt = i1.tdiv i2 :=
        Int64.toInt_ofInt_of_le (by omega) (by omega)
      rw [← he]; exact int64ToInt_result h
  · obtain ⟨j1, j2, e1, e2, hr⟩ := h
    rw [← h1.unique e1, ← h2.unique e2] at hr; exact hr

/-- `lean_int_div_exact` is correct; on divisible arguments its quotient
is `Int.divExact`'s (`Int.ediv`). -/
theorem intDivExact_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a1 a2 r : Nat} {i1 i2 : Int} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h1 : IsInt V.heap a1 i1) (h2 : IsInt V.heap a2 i2)
    (h : IntDivExact E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsInt V'.heap r (i1.tdiv i2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0)
        (fun c => if SmallInt (i1.tdiv i2) then 0 else single r c) ∧
      (i2 ∣ i1 → i1.tdiv i2 = i1 / i2) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  obtain ⟨a, b, c, d⟩ := IntResult.facts hV hS (intDivExact_result h1 h2 h)
  exact ⟨a, b, c, fun hd => Int.tdiv_eq_ediv_of_dvd hd, d⟩

/-- `lean_nat_powmod` returns the representation of `a1 ^ a2 % a3`. -/
theorem natPowMod_result {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 a3 n1 n2 n3 : Nat}
    {out : Outcome (Nat × AllocView × ByteReader)} (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h3 : IsNat V.heap a3 n3) (hok : n3 = 0 → PowOK n1 n2)
    (h : NatPowMod E a1 a2 a3 V rd out) : NatResult E (n1 ^ n2 % n3) V rd out := by
  obtain ⟨m1, m2, m3, e1, e2, e3, h⟩ := h
  rw [← h1.unique e1, ← h2.unique e2, ← h3.unique e3] at h
  split at h
  · rename_i hz; subst hz; rw [Nat.mod_zero]; exact natPow_result h1 h2 (hok rfl) h
  · split at h
    · rename_i h1'; subst h1'; subst h; rw [Nat.mod_one]; exact NatResult.of_box (by decide)
    · exact h

/-- `lean_nat_powmod` is correct on its domain: the result represents
`Nat.powMod n1 n2 n3`. -/
theorem natPowMod_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a1 a2 a3 n1 n2 n3 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h1 : IsNat V.heap a1 n1) (h2 : IsNat V.heap a2 n2) (h3 : IsNat V.heap a3 n3)
    (hok : n3 = 0 → PowOK n1 n2) (h : NatPowMod E a1 a2 a3 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (Nat.powMod n1 n2 n3) ∧
      RCBalanced V.heap V'.heap (fun _ => 0)
        (fun c => if SmallNat (n1 ^ n2 % n3) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  rw [Nat.powMod_def]; exact NatResult.facts hV hS (natPowMod_result h1 h2 h3 hok h)

/-- A `Nat`'s bit length is small: below `64 * digitCount n`, which a big
`Nat`'s bound keeps below `2 ^ 63`. -/
theorem IsNat.log2_small {H : LeanHeap} {w n : Nat} (h : IsNat H w n) : SmallNat (Nat.log2 n) := by
  by_cases hs : SmallNat n
  · exact smallNat_of_lt (Nat.lt_of_le_of_lt (Nat.log2_le_self n) (lt_two_pow_63_of_small hs))
  · have hb := h.bytes_le hs
    have hn0 : n ≠ 0 := by rintro rfl; exact hs (by decide)
    have hd : Nat.log2 n < 64 * digitCount n := by
      simp only [digitCount, hn0, ite_false]; omega
    simp only [Layout.bigMaxBytes] at hb
    exact smallNat_of_lt (by omega)

theorem IsNat.trailingZeros_small {H : LeanHeap} {w n : Nat} (h : IsNat H w n) :
    SmallNat (Nat.trailingZeros n) := by
  by_cases hn : n = 0
  · subst hn; exact smallNat_of_lt (by decide)
  · have := Nat.trailingZeros_lt_of_lt_two_pow hn ((Nat.log2_lt hn).mp (Nat.lt_succ_self _))
    have := lt_two_pow_63_of_small h.log2_small
    exact smallNat_of_lt (by omega)

/-- `lean_nat_log2` is correct: the result represents `Nat.log2 n`, and
nothing changes. -/
theorem natLog2_correct {V V' : AllocView} {rd rd' : ByteReader} {a n r : Nat}
    (ha : IsNat V.heap a n) (h : NatLog2 a V rd (.ok (r, V', rd'))) :
    IsNat V'.heap r (Nat.log2 n) ∧ V' = V ∧ rd' = rd := by
  obtain ⟨m, hm, h⟩ := h
  rw [← ha.unique hm] at h
  cases h
  exact ⟨(IsNat.small ha.log2_small).mpr rfl, rfl, rfl⟩

/-- `lean_nat_trailing_zeros` is correct. -/
theorem natTrailingZeros_correct {V V' : AllocView} {rd rd' : ByteReader} {a n r : Nat}
    (ha : IsNat V.heap a n) (h : NatTrailingZeros a V rd (.ok (r, V', rd'))) :
    IsNat V'.heap r (Nat.trailingZeros n) ∧ V' = V ∧ rd' = rd := by
  obtain ⟨m, hm, h⟩ := h
  rw [← ha.unique hm] at h
  cases h
  exact ⟨(IsNat.small ha.trailingZeros_small).mpr rfl, rfl, rfl⟩

/-- An `Int`'s magnitude represents a `Nat` in the same heap's terms:
its trailing zeros are small. -/
theorem IsInt.trailingZeros_small {H : LeanHeap} {w : Nat} {i : Int} (h : IsInt H w i) :
    SmallNat (Int.trailingZeros i) := by
  rw [Int.trailingZeros_eq_natAbs]
  by_cases hn : i.natAbs = 0
  · rw [hn]; exact smallNat_of_lt (by decide)
  have hlog : Nat.log2 i.natAbs < 2 ^ 63 := by
    by_cases hs : SmallInt i
    · simp only [SmallInt, Layout.minSmallInt, Layout.maxSmallInt] at hs
      have := Nat.log2_le_self i.natAbs; omega
    · have hb := h.bytes_le hs
      have hd : Nat.log2 i.natAbs < 64 * digitCount i.natAbs := by
        simp only [digitCount, hn, ite_false]; omega
      simp only [Layout.bigMaxBytes] at hb; omega
  have := Nat.trailingZeros_lt_of_lt_two_pow hn ((Nat.log2_lt hn).mp (Nat.lt_succ_self _))
  exact smallNat_of_lt (by omega)

/-- `lean_int_trailing_zeros` is correct. -/
theorem intTrailingZeros_correct {V V' : AllocView} {rd rd' : ByteReader} {a r : Nat} {i : Int}
    (ha : IsInt V.heap a i) (h : IntTrailingZeros a V rd (.ok (r, V', rd'))) :
    IsNat V'.heap r (Int.trailingZeros i) ∧ V' = V ∧ rd' = rd := by
  obtain ⟨j, hj, h⟩ := h
  rw [← ha.unique hj] at h
  cases h
  exact ⟨(IsNat.small ha.trailingZeros_small).mpr rfl, rfl, rfl⟩

/-- `lean_nat_hash` is correct: the hash of the value, and nothing
changes. -/
theorem natHash_correct {V V' : AllocView} {rd rd' : ByteReader} {a n : Nat} {h : UInt64}
    (ha : IsNat V.heap a n) (hc : NatHash a V rd (.ok (h, V', rd'))) :
    h = natHash n ∧ V' = V ∧ rd' = rd := by
  simp only [NatHash] at hc
  split at hc
  · rename_i hsc
    obtain ⟨s, -, u⟩ := ha.unbox_of_scalar hsc
    cases hc
    simp [natHash, s, u]
  · rename_i hsc
    obtain ⟨m, hm, hc⟩ := hc
    rw [← ha.unique hm] at hc
    cases hc
    have hs : ¬ SmallNat n := fun hs => hsc (ha.isScalar_iff.mpr hs)
    simp [natHash, hs]

/-- `lean_int_dec_nonneg` is correct. -/
theorem intDecNonneg_correct {V V' : AllocView} {rd rd' : ByteReader} {a : Nat} {i : Int} {b : Bool}
    (ha : IsInt V.heap a i) (h : IntDecNonneg a V rd (.ok (b, V', rd'))) :
    b = decide (0 ≤ i) ∧ V' = V ∧ rd' = rd := by
  simp only [IntDecNonneg] at h
  split at h
  · rename_i hsc
    obtain ⟨-, e⟩ := ha.scalarToInt hsc
    cases h; rw [e]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨j, hj, h⟩ := h
    rw [← ha.unique hj] at h
    cases h; exact ⟨rfl, rfl, rfl⟩

/-- A non-negative `Int` and its `Nat` have the same big bytes. -/
theorem bigIntBytes_ofNat (n : Nat) : bigIntBytes (n : Int) = bigNatBytes n := by
  simp [bigIntBytes]

/-- A big `Nat` is a big `Int`, held by the same object. -/
theorem IsNat.toInt_big {H : LeanHeap} {w n : Nat} (h : IsNat H w n) (hs : ¬ SmallNat n) :
    IsInt H w (n : Int) := by
  have hi : ¬ SmallInt (n : Int) := by
    simp only [SmallNat, SmallInt, Layout.maxSmallNat, Layout.minSmallInt,
      Layout.maxSmallInt] at hs ⊢; omega
  simp only [IsInt, hi, ite_false, bigIntBytes_ofNat]
  exact (IsNat.big hs).mp h

/-- `lean_nat_to_int` is correct: the result represents the value as an
`Int`; the call keeps the view consistent and changes no object. A
result that is not fresh is the argument, whose reference it is. -/
theorem natToInt_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a n r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (ha : IsNat V.heap a n) (h : NatToInt E a V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsInt V'.heap r (n : Int) ∧ ∀ c o, V.heap c = some o → V'.heap c = some o := by
  simp only [NatToInt] at h
  split at h
  · rename_i hsc
    obtain ⟨s, hb, u⟩ := ha.unbox_of_scalar hsc
    split at h
    · rename_i hle
      cases h
      refine ⟨hV, ?_, fun _ _ h => h⟩
      have hs : SmallInt (n : Int) := by
        simp only [SmallInt, Layout.minSmallInt, Layout.maxSmallInt] at hle ⊢; omega
      simp only [IsInt, hs, ite_true, hb]
      simp only [Layout.maxSmallInt] at hle
      have : ((n : Int) % 2 ^ 32).toNat = n := by omega
      rw [this, box_smallNat s]
    · have e : (UInt64.ofNat (unbox a)).toNat = n := by
        have := lt_two_pow_63_of_small s
        rw [UInt64.toNat_ofNat', u]; omega
      obtain ⟨h1, h2, -, h4⟩ := IntResult.facts hV hS (i := (UInt64.ofNat (unbox a)).toNat) h
      rw [e] at h2; exact ⟨h1, h2, h4⟩
  · rename_i hsc
    cases h
    exact ⟨hV, ha.toInt_big (fun hs => hsc (ha.isScalar_iff.mpr hs)), fun _ _ h => h⟩

/-- `lean_int_to_int` on the 64-bit target is correct. -/
theorem intToInt_correct {V V' : AllocView} {rd rd' : ByteReader} {n : Int32} {r : Nat}
    (h : IntToInt n V rd (.ok (r, V', rd'))) : IsInt V'.heap r n.toInt ∧ V' = V ∧ rd' = rd := by
  cases h
  have hs : SmallInt n.toInt := by
    have := n.le_toInt; have := n.toInt_lt
    simp only [SmallInt, Layout.minSmallInt, Layout.maxSmallInt]; omega
  exact ⟨by simp [IsInt, hs], rfl, rfl⟩

/-- A non-negative big `Int`'s object holds its `Nat`. -/
theorem IsInt.toNat_big {H : LeanHeap} {w : Nat} {i : Int} (h : IsInt H w i) (h0 : 0 ≤ i)
    (hs : ¬ SmallNat i.toNat) : IsNat H w i.toNat := by
  have hi : ¬ SmallInt i := by
    simp only [SmallNat, SmallInt, Layout.maxSmallNat, Layout.minSmallInt,
      Layout.maxSmallInt] at hs ⊢; omega
  simp only [IsInt, hi, ite_false] at h
  rw [show i = (i.toNat : Int) by omega, bigIntBytes_ofNat] at h
  exact (IsNat.big hs).mpr h

/-- `lean_big_int_to_nat` is correct on its domain: the result
represents the value as a `Nat` and the view stays consistent; a small
value's call consumes the argument's reference (`RCBalanced` with
`single a` consumed) and changes nothing outside its reach, and a big
one's returns the argument, changing nothing. -/
theorem bigIntToNat_correct {V V' : AllocView} {rd rd' : ByteReader} {ext own : Nat → Nat}
    {a r : Nat} {i : Int} (hV : V.WF A rd) (hpre : BigIntToNatPre ext own a V) (ha : IsInt V.heap a i)
    (h : BigIntToNat a V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r i.toNat ∧
      if SmallNat i.toNat then RCBalanced V.heap V'.heap (single a) (fun _ => 0) ∧
        FrameOK V.heap V'.heap (Reachable V.heap (· = a))
      else r = a ∧ V' = V ∧ rd' = rd := by
  obtain ⟨⟨j, hj, h0, hdrop⟩, -, -⟩ := hpre
  obtain ⟨k, hk, h⟩ := h
  have e1 := ha.unique hj
  have e2 := ha.unique hk
  subst e1; subst e2
  split at h
  · rename_i hs
    obtain ⟨⟨hS, hle, hown⟩, -⟩ := hdrop hs
    have hext : 1 ≤ ext a := Nat.le_trans hown (hle a)
    obtain ⟨V₁, rd₁, he, hd⟩ := h
    cases he
    exact ⟨hV.drop hS hext hd, (IsNat.small hs).mpr rfl, by
      simp only [hs, ite_true]; exact DecRef.rcBalanced hV hS hext hd⟩
  · rename_i hs
    cases h
    exact ⟨hV, ha.toNat_big h0 hs, by simp [hs]⟩

/-- `lean_int_to_nat` is correct on a non-negative `Int`: as
`lean_big_int_to_nat`, and a tagged scalar is its own `Nat`. -/
theorem intToNat_correct {V V' : AllocView} {rd rd' : ByteReader} {ext own : Nat → Nat}
    {a r : Nat} {i : Int} (hV : V.WF A rd) (ha : IsInt V.heap a i) (h0 : 0 ≤ i)
    (hpre : ¬ IsScalar a → BigIntToNatPre ext own a V) (h : IntToNat a V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r i.toNat := by
  simp only [IntToNat] at h
  split at h
  · rename_i hsc
    cases h
    obtain ⟨hs, -⟩ := ha.scalarToInt hsc
    have hsn : SmallNat i.toNat := by
      simp only [SmallInt, SmallNat, Layout.minSmallInt, Layout.maxSmallInt,
        Layout.maxSmallNat] at hs ⊢; omega
    refine ⟨hV, (IsNat.small hsn).mpr ?_⟩
    simp only [IsInt, hs, ite_true] at ha
    have e : (i % 2 ^ 32).toNat = i.toNat := by
      simp only [SmallInt, Layout.minSmallInt, Layout.maxSmallInt] at hs; omega
    rw [ha, e]
  · rename_i hsc
    obtain ⟨h1, h2, -⟩ := bigIntToNat_correct hV (hpre hsc) ha h
    exact ⟨h1, h2⟩

/-- The value `decimalLitValue` gives a literal is that of its digits. -/
theorem decimalLitValue_digits {bs : List UInt8} (h : ∀ c ∈ bs, IsDigit c) :
    decimalLitValue bs = some (decimalValue bs) := by
  have hf : bs.filter (· != underscore) = bs := List.filter_eq_self.mpr fun c hc => by
    have := h c hc
    simp only [bne_iff_ne, ne_eq]; intro e; subst e; revert this; decide
  have ha : (bs.all fun c => decide (IsDigit c) || c == underscore) = true := by
    simp only [List.all_eq_true]; intro c hc; simp [h c hc]
  simp only [decimalLitValue, hf, ha, ite_true]

/-- A heap object of a big `Nat` is live. -/
theorem IsNat.live_of_not_scalar {H : LeanHeap} {w n : Nat} (h : IsNat H w n) (hw : ¬ IsScalar w) :
    H.Live w := by
  have hs : ¬ SmallNat n := fun hs => hw (h.isScalar_iff.mpr hs)
  obtain ⟨⟨-, hdr, cap, hh, -⟩, -⟩ := (IsNat.big hs).mp h
  simp [LeanHeap.Live, hh]

/-- A view's `Nat` survives a step that keeps every object. -/
theorem IsNat.mono {H H' : LeanHeap} {w n : Nat} (h : IsNat H w n)
    (hk : ∀ c o, H c = some o → H' c = some o) : IsNat H' w n := by
  by_cases hs : SmallNat n
  · exact (IsNat.small hs).mpr ((IsNat.small hs).mp h)
  · obtain ⟨⟨hp, hdr, cap, hh, ht, he⟩, hl⟩ := (IsNat.big hs).mp h
    exact (IsNat.big hs).mpr ⟨⟨hp, hdr, cap, hk _ _ hh, ht, he⟩, hl⟩

/-- `lean_decode_decimal_lit` is correct on its domain: the view stays
consistent and the result represents the literal's value, an
`Option Nat` (`none` as `lean_box(0)`, `some n` as a constructor whose
field represents `n`). -/
theorem decodeDecimalLit_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext own : Nat → Nat} {s r : Nat} {str : String} (hV : V.WF A rd)
    (hpre : DecodeDecimalLitPre ext own s V) (hs : IsString V.heap s str)
    (h : DecodeDecimalLit E s V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ LeanRepr.boxed V'.heap (decimalLitValue str.toUTF8.data.toList) r := by
  obtain ⟨-, ⟨hS, hle, hown⟩, -⟩ := hpre
  have hext : 1 ≤ ext s := Nat.le_trans hown (hle s)
  obtain ⟨str', hs', h⟩ := h
  have e : str'.toUTF8.data.toList = str.toUTF8.data.toList := by
    obtain ⟨-, h1, c1, e1, -⟩ := hs
    obtain ⟨-, h2, c2, e2, -⟩ := hs'
    rw [e1] at e2
    simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.string.injEq] at e2
    exact e2.2.2.2.symm
  rw [e] at h
  split at h
  · rename_i hn
    obtain ⟨rfl, hd⟩ := h
    rw [hn]
    exact ⟨hV.drop hS hext hd, rfl⟩
  · rename_i n hn
    obtain ⟨rd₀, V₁, rd₁, hsc, hd, w, V₂, rd₂, hr, hc⟩ := h
    have hV₀ := hV.scratch hsc
    have hV₁ := hV₀.drop hS hext hd
    have hS₁ := hS.of_rcBalanced (DecRef.rcBalanced hV₀ hS hext hd).1 fun x => by
      by_cases hx : x = s
      · subst hx; rw [single_self]; exact hext
      · rw [single_ne hx]; exact Nat.zero_le _
    obtain ⟨hV₂, hw, -, -⟩ := NatResult.facts hV₁ hS₁ hr
    obtain ⟨hf, rd₃, hsc₃, hw₃, ho, rfl⟩ := hc
    have hlive : ∀ x ∈ (ctorObj 1 [w]).2.refs, V₂.heap.Live x := fun x hx => by
      simp only [ctorObj, ObjBody.refs, ObjBody.fields, List.mem_filter, List.mem_singleton,
        Bool.not_eq_true', decide_eq_false_iff_not] at hx
      obtain ⟨rfl, hx⟩ := hx
      exact hw.live_of_not_scalar (by simpa using hx)
    obtain ⟨hV', hnone⟩ := (hV₂.scratch hsc₃).addObj hf hw₃ ho hlive
    have hptr : IsObjPtr r := by
      obtain ⟨hpos, -, ⟨hr0, hr8, hrlt⟩, -⟩ := hf
      exact ⟨hr0, hr8, by have _htl := A.top_le; (try simp only [addrSpace] at hrlt); omega⟩
    have hkeep : ∀ c o, V₂.heap c = some o → (V₂.addObj r (ctorObj 1 [w])).heap c = some o :=
      fun c o hc => by
        have : c ≠ r := fun e => by subst e; rw [hnone] at hc; cases hc
        simp [AllocView.addObj, LeanHeap.set, this, hc]
    rw [hn]
    refine ⟨hV', w, ⟨hptr, ⟨1, align8 (ctorSize 1 0), 1, 1⟩, ?_, rfl, rfl⟩, hw.mono hkeep⟩
    simp [AllocView.addObj, LeanHeap.set, ctorObj]

/-! ## Non-vacuity -/

/-- A query's domain holds for every `Nat` with a representation:
the box of a small one. -/
theorem natReadPre_dom (n : Nat) (h : SmallNat n) (V : AllocView) : NatReadPre (box n) V :=
  ⟨n, (IsNat.small h).mpr rfl⟩

/-- The inline multiplication's and exact division's domain is not
empty: two boxes, in the empty view. -/
theorem natInlinePre_dom : NatInlinePre (box 3) (box 4) (.ofHeap .empty) :=
  ⟨⟨3, 4, (IsNat.small (by decide)).mpr rfl, (IsNat.small (by decide)).mpr rfl⟩,
    fun h => absurd ⟨by decide, by decide⟩ h⟩

/-- `lean_nat_powmod`'s domain is not empty: `3 ^ 4 % 5` on boxes, in
the empty view. -/

theorem natPowModPre_dom : NatPowModPre (box 3) (box 4) (box 5) (.ofHeap .empty) :=
  ⟨3, 4, 5, (IsNat.small (by decide)).mpr rfl, (IsNat.small (by decide)).mpr rfl,
    (IsNat.small (by decide)).mpr rfl, fun h => absurd h (by decide), fun _ =>
    ⟨fun _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h,
     fun _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h,
     fun _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h⟩⟩

end LeanObjectModel
