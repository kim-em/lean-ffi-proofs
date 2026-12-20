/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`lffi_siphash13`, SipHash-1-3 of one 64-bit word under a 128-bit key (the
fixture `c/csrc/src/siphash13.c`): the unit `include_c` freezes from the
bridge's lean.h-free copy `c/src/siphash13_stdint.c`, its AST, and the
Lean function it computes.
-/
import LeanCFrontendEmbed
import LeanCFrontend.Check.Soundness
import VerifiedCCSpec.Correctness
import VerifiedCCSpec.Frontend.Slice

namespace LffiBridge.Examples.SipHash

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### The Lean function

A copy of `LeanFFIC.Fixtures.SipHash` (`c/LeanFFIC/Fixtures/SipHash.lean`),
which the bridge cannot import. -/

/-- Rotate left by `n` bits, for `0 < n < 64`. -/
def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- The state: four 64-bit words. -/
structure State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64
  deriving BEq, Repr

/-- One SipRound. -/
def sipRound (s : State) : State :=
  let v0 := s.v0 + s.v1
  let v1 := rotl s.v1 13 ^^^ v0
  let v0 := rotl v0 32
  let v2 := s.v2 + s.v3
  let v3 := rotl s.v3 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl v3 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl v1 17 ^^^ v2
  let v2 := rotl v2 32
  ⟨v0, v1, v2, v3⟩

/-- `n` SipRounds. -/
def sipRounds : Nat → State → State
  | 0, s => s
  | n + 1, s => sipRounds n (sipRound s)

/-- SipHash-`c`-`d` of the 8-byte message `m` (little-endian) under the
key `(k0, k1)`. -/
def sipHash (c d : Nat) (k0 k1 m : UInt64) : UInt64 :=
  let s : State := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
    k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let compress (s : State) (b : UInt64) : State :=
    let s := sipRounds c { s with v3 := s.v3 ^^^ b }
    { s with v0 := s.v0 ^^^ b }
  let s := compress s m
  let s := compress s ((8 : UInt64) <<< 56)
  let s := sipRounds d { s with v2 := s.v2 ^^^ 0xff }
  s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

/-- SipHash-1-3: what `lffi_siphash13` computes. -/
def siphash13 (k0 k1 m : UInt64) : UInt64 := sipHash 1 3 k0 k1 m

/-! ### The unit -/

/-- The unit, frozen from `c/src/siphash13_stdint.c` (which includes
`<stdint.h>`) under the manifest `c/lffi.json`; refreshed by
`lean-cfront-embed update`. -/
def unit : Embed.Included := include_c "siphash13_stdint.c" using "../../c/lffi.json"

/-- The program the statements take: the first slice of the frozen unit. -/
def prog : Ast.Program := (VerifiedCC.Frontend.Slice.intake (fun _ => false) unit.elaborated.program).1

-- The slice rejects nothing.
#guard (VerifiedCC.Frontend.Slice.intake (fun _ => false) unit.elaborated.program).2.isEmpty

/-- **The frozen program is well typed** (`LeanCImplements`'s `WellTyped`
conjunct, PLAN.md's `FrozenUnits.typed`): one kernel reduction of the
frontend's checker on the frozen literal (`decide +kernel`, no
`native_decide`). -/
theorem unit_wellTyped : Check.WellTyped Target.x86_64_linux unit.elaborated.program :=
  Check.wellTyped_of_isOk (by decide +kernel)

/-! ### Its AST

Written with builders whose positions are given in the order the AST
prints them (post-order). -/

def ps (l c o : Nat) : SrcPos := { file := "src/siphash13_stdint.c", line := l, col := c, offset := o }

def u64 : QualType := .mk (.int .ulong) {} (some "uint64_t")
def ulong : QualType := .mk (.int .ulong) {} none
def ullong : QualType := .mk (.int .ullong) {} none
def tInt : QualType := .mk (.int .int) {} none

def var (x : String) (t : QualType) (p : SrcPos) : Expr := .mk (.var (.local x)) t .lvalue p
/-- The read of the `uint64_t` variable `x`. -/
def rdP (x : String) (p₁ p₂ : SrcPos) : Expr := .mk (.conv .lvalue (var x u64 p₁) false false) u64 .rvalue p₂
def rdI (x : String) (p₁ p₂ : SrcPos) : Expr := .mk (.conv .lvalue (var x tInt p₁) false false) tInt .rvalue p₂

/-- `lffi_rotl`'s type, `uint64_t (uint64_t, int)`. -/
def rotlFT : FunType := .mk u64 [u64, tInt] false true
def fnQT : QualType := .mk (.function rotlFT) {} none
def fnPtrQT : QualType := .mk (.pointer fnQT) {} none

/-! #### `lffi_rotl` -/

/-- `(x << b) | (x >> (64 - b))`. -/
def rotlE : Expr :=
  .mk (.arith .bitOr (.unsigned 64)
    (.mk (.arith .shl (.unsigned 64) (rdP "x" (ps 16 56 2269) (ps 16 56 2269)) (rdI "b" (ps 16 61 2274) (ps 16 61 2274))
      false) u64 .rvalue (ps 16 58 2271))
    (.mk (.arith .shr (.unsigned 64) (rdP "x" (ps 16 67 2280) (ps 16 67 2280))
      (.mk (.arith .sub (.signed 32) (.mk (.intConst 64) tInt .rvalue (ps 16 73 2286))
        (rdI "b" (ps 16 78 2291) (ps 16 78 2291)) false) tInt .rvalue (ps 16 76 2289))
      false) u64 .rvalue (ps 16 69 2282))
    false) ulong .rvalue (ps 16 64 2277)

def lvX : LocalVar := { name := "x", source := "x", type := u64, align := 8, loc := ps 16 36 2249 }
def lvB : LocalVar := { name := "b", source := "b", type := tInt, align := 4, loc := ps 16 43 2256 }

def rBody : FunctionBody :=
  { params := #[{ var := lvX, incoming := u64, fenvAccess := false }, { var := lvB, incoming := tInt, fenvAccess := false }],
    locals := #[], knr := false, body := .block #[] #[.ret (some rotlE)] }

def rSym : Sym := ⟨some 0, "lffi_rotl"⟩

/-! #### `lffi_siphash13` -/

/-- `x = k ^ C` (a declaration's initialiser). -/
def initXor (x k : String) (c : Int) (p₀ p₁ p₂ p₃ p₄ p₅ : SrcPos) : Stmt :=
  .init x #[.store #[] (.mk (.conv .assign
    (.mk (.arith .bitXor (.unsigned 64) (.mk (.conv .usualArith (rdP k p₀ p₁) false false) ullong .rvalue p₂)
      (.mk (.intConst c) ullong .rvalue p₃) false) ullong .rvalue p₄) false false) ulong .rvalue p₅)]

/-- `b = (uint64_t)8 << 56`. -/
def initB (p₀ p₁ p₂ p₃ : SrcPos) : Stmt :=
  .init "b" #[.store #[] (.mk (.arith .shl (.unsigned 64)
    (.mk (.conv .cast (.mk (.intConst 8) tInt .rvalue p₀) true false) u64 .rvalue p₁)
    (.mk (.intConst 56) tInt .rvalue p₂) false) u64 .rvalue p₃)]

/-- `x op= y`. -/
def cmpV (o : ArithOp) (x y : String) (p₀ p₁ p₂ p₃ : SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign o (.unsigned 64) (var x u64 p₀) (rdP y p₁ p₂) ulong .usualArith .assign false) ulong
    .rvalue p₃)

/-- `v2 ^= 0xff`. -/
def cmpFF (p₀ p₁ p₂ p₃ : SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign .bitXor (.unsigned 64) (var "v2" u64 p₀)
    (.mk (.conv .usualArith (.mk (.intConst 255) tInt .rvalue p₁) false false) ulong .rvalue p₂) ulong .usualArith
    .assign false) ulong .rvalue p₃)

/-- The designator `lffi_rotl`, decayed. -/
def rotlD (p₁ p₂ : SrcPos) : Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "lffi_rotl" none)) fnQT .lvalue p₁) false false) fnPtrQT .rvalue p₂

/-- The call `lffi_rotl(x, n)`. -/
def rotlCall (x : String) (n : Int) (p₁ p₂ p₃ p₄ p₅ p₆ : SrcPos) : Expr :=
  .mk (.call (rotlD p₁ p₂) #[rdP x p₃ p₄, .mk (.intConst n) tInt .rvalue p₅] rotlFT false) ulong .rvalue p₆

/-- `x = lffi_rotl(x, n)`. -/
def callS (x : String) (n : Int) (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : SrcPos) : Stmt :=
  .expr (.mk (.assign (var x u64 p₀) (rotlCall x n p₁ p₂ p₃ p₄ p₅ p₆)) ulong .rvalue p₇)

/-- The statements of one `LFFI_SIPROUND`, at the positions `P 0`, `P 1`, …. -/
def roundStmts (P : Nat → SrcPos) : List Stmt :=
  [cmpV .add "v0" "v1" (P 0) (P 1) (P 2) (P 3),
   callS "v1" 13 (P 4) (P 5) (P 6) (P 7) (P 8) (P 9) (P 10) (P 11),
   cmpV .bitXor "v1" "v0" (P 12) (P 13) (P 14) (P 15),
   callS "v0" 32 (P 16) (P 17) (P 18) (P 19) (P 20) (P 21) (P 22) (P 23),
   cmpV .add "v2" "v3" (P 24) (P 25) (P 26) (P 27),
   callS "v3" 16 (P 28) (P 29) (P 30) (P 31) (P 32) (P 33) (P 34) (P 35),
   cmpV .bitXor "v3" "v2" (P 36) (P 37) (P 38) (P 39),
   cmpV .add "v0" "v3" (P 40) (P 41) (P 42) (P 43),
   callS "v3" 21 (P 44) (P 45) (P 46) (P 47) (P 48) (P 49) (P 50) (P 51),
   cmpV .bitXor "v3" "v0" (P 52) (P 53) (P 54) (P 55),
   cmpV .add "v2" "v1" (P 56) (P 57) (P 58) (P 59),
   callS "v1" 17 (P 60) (P 61) (P 62) (P 63) (P 64) (P 65) (P 66) (P 67),
   cmpV .bitXor "v1" "v2" (P 68) (P 69) (P 70) (P 71),
   callS "v2" 32 (P 72) (P 73) (P 74) (P 75) (P 76) (P 77) (P 78) (P 79)]

/-- One `LFFI_SIPROUND`: `do { … } while (0)`. -/
def roundS (P : Nat → SrcPos) : Stmt :=
  .doWhile (.block #[] (roundStmts P).toArray) (.mk (.intConst 0) tInt .rvalue (P 80))

/-- A read of `x`, for the return. -/
def xorE (a b : Expr) (p : SrcPos) : Expr := .mk (.arith .bitXor (.unsigned 64) a b false) ulong .rvalue p

/-- `return v0 ^ v1 ^ v2 ^ v3;`. -/
def retE (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ : SrcPos) : Expr :=
  xorE (xorE (xorE (rdP "v0" p₀ p₁) (rdP "v1" p₂ p₃) p₄) (rdP "v2" p₅ p₆) p₇) (rdP "v3" p₈ p₉) p₁₀

def retS (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ : SrcPos) : Stmt := .ret (some (retE p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀))

/-- The positions of the five `LFFI_SIPROUND` expansions, in the order `roundS` takes them. -/
def rposs : List (List SrcPos) := [
  [ps 32 12 2618, ps 32 12 2624, ps 32 12 2624, ps 32 12 2621, ps 32 12 2628, ps 32 12 2633, ps 32 12 2633, ps 32 12 2643, ps 32 12 2643, ps 32 12 2647, ps 32 12 2642, ps 32 12 2631, ps 32 12 2652, ps 32 12 2658, ps 32 12 2658, ps 32 12 2655, ps 32 12 2662, ps 32 12 2667, ps 32 12 2667, ps 32 12 2677, ps 32 12 2677, ps 32 12 2681, ps 32 12 2676, ps 32 12 2665, ps 32 12 2686, ps 32 12 2692, ps 32 12 2692, ps 32 12 2689, ps 32 12 2696, ps 32 12 2701, ps 32 12 2701, ps 32 12 2711, ps 32 12 2711, ps 32 12 2715, ps 32 12 2710, ps 32 12 2699, ps 32 12 2720, ps 32 12 2726, ps 32 12 2726, ps 32 12 2723, ps 32 12 2730, ps 32 12 2736, ps 32 12 2736, ps 32 12 2733, ps 32 12 2740, ps 32 12 2745, ps 32 12 2745, ps 32 12 2755, ps 32 12 2755, ps 32 12 2759, ps 32 12 2754, ps 32 12 2743, ps 32 12 2764, ps 32 12 2770, ps 32 12 2770, ps 32 12 2767, ps 32 12 2774, ps 32 12 2780, ps 32 12 2780, ps 32 12 2777, ps 32 12 2784, ps 32 12 2789, ps 32 12 2789, ps 32 12 2799, ps 32 12 2799, ps 32 12 2803, ps 32 12 2798, ps 32 12 2787, ps 32 12 2808, ps 32 12 2814, ps 32 12 2814, ps 32 12 2811, ps 32 12 2818, ps 32 12 2823, ps 32 12 2823, ps 32 12 2833, ps 32 12 2833, ps 32 12 2837, ps 32 12 2832, ps 32 12 2821, ps 32 12 2851],
  [ps 33 12 2880, ps 33 12 2886, ps 33 12 2886, ps 33 12 2883, ps 33 12 2890, ps 33 12 2895, ps 33 12 2895, ps 33 12 2905, ps 33 12 2905, ps 33 12 2909, ps 33 12 2904, ps 33 12 2893, ps 33 12 2914, ps 33 12 2920, ps 33 12 2920, ps 33 12 2917, ps 33 12 2924, ps 33 12 2929, ps 33 12 2929, ps 33 12 2939, ps 33 12 2939, ps 33 12 2943, ps 33 12 2938, ps 33 12 2927, ps 33 12 2948, ps 33 12 2954, ps 33 12 2954, ps 33 12 2951, ps 33 12 2958, ps 33 12 2963, ps 33 12 2963, ps 33 12 2973, ps 33 12 2973, ps 33 12 2977, ps 33 12 2972, ps 33 12 2961, ps 33 12 2982, ps 33 12 2988, ps 33 12 2988, ps 33 12 2985, ps 33 12 2992, ps 33 12 2998, ps 33 12 2998, ps 33 12 2995, ps 33 12 3002, ps 33 12 3007, ps 33 12 3007, ps 33 12 3017, ps 33 12 3017, ps 33 12 3021, ps 33 12 3016, ps 33 12 3005, ps 33 12 3026, ps 33 12 3032, ps 33 12 3032, ps 33 12 3029, ps 33 12 3036, ps 33 12 3042, ps 33 12 3042, ps 33 12 3039, ps 33 12 3046, ps 33 12 3051, ps 33 12 3051, ps 33 12 3061, ps 33 12 3061, ps 33 12 3065, ps 33 12 3060, ps 33 12 3049, ps 33 12 3070, ps 33 12 3076, ps 33 12 3076, ps 33 12 3073, ps 33 12 3080, ps 33 12 3085, ps 33 12 3085, ps 33 12 3095, ps 33 12 3095, ps 33 12 3099, ps 33 12 3094, ps 33 12 3083, ps 33 12 3113],
  [ps 35 3 3147, ps 35 3 3153, ps 35 3 3153, ps 35 3 3150, ps 35 3 3157, ps 35 3 3162, ps 35 3 3162, ps 35 3 3172, ps 35 3 3172, ps 35 3 3176, ps 35 3 3171, ps 35 3 3160, ps 35 3 3181, ps 35 3 3187, ps 35 3 3187, ps 35 3 3184, ps 35 3 3191, ps 35 3 3196, ps 35 3 3196, ps 35 3 3206, ps 35 3 3206, ps 35 3 3210, ps 35 3 3205, ps 35 3 3194, ps 35 3 3215, ps 35 3 3221, ps 35 3 3221, ps 35 3 3218, ps 35 3 3225, ps 35 3 3230, ps 35 3 3230, ps 35 3 3240, ps 35 3 3240, ps 35 3 3244, ps 35 3 3239, ps 35 3 3228, ps 35 3 3249, ps 35 3 3255, ps 35 3 3255, ps 35 3 3252, ps 35 3 3259, ps 35 3 3265, ps 35 3 3265, ps 35 3 3262, ps 35 3 3269, ps 35 3 3274, ps 35 3 3274, ps 35 3 3284, ps 35 3 3284, ps 35 3 3288, ps 35 3 3283, ps 35 3 3272, ps 35 3 3293, ps 35 3 3299, ps 35 3 3299, ps 35 3 3296, ps 35 3 3303, ps 35 3 3309, ps 35 3 3309, ps 35 3 3306, ps 35 3 3313, ps 35 3 3318, ps 35 3 3318, ps 35 3 3328, ps 35 3 3328, ps 35 3 3332, ps 35 3 3327, ps 35 3 3316, ps 35 3 3337, ps 35 3 3343, ps 35 3 3343, ps 35 3 3340, ps 35 3 3347, ps 35 3 3352, ps 35 3 3352, ps 35 3 3362, ps 35 3 3362, ps 35 3 3366, ps 35 3 3361, ps 35 3 3350, ps 35 3 3380],
  [ps 35 18 3389, ps 35 18 3395, ps 35 18 3395, ps 35 18 3392, ps 35 18 3399, ps 35 18 3404, ps 35 18 3404, ps 35 18 3414, ps 35 18 3414, ps 35 18 3418, ps 35 18 3413, ps 35 18 3402, ps 35 18 3423, ps 35 18 3429, ps 35 18 3429, ps 35 18 3426, ps 35 18 3433, ps 35 18 3438, ps 35 18 3438, ps 35 18 3448, ps 35 18 3448, ps 35 18 3452, ps 35 18 3447, ps 35 18 3436, ps 35 18 3457, ps 35 18 3463, ps 35 18 3463, ps 35 18 3460, ps 35 18 3467, ps 35 18 3472, ps 35 18 3472, ps 35 18 3482, ps 35 18 3482, ps 35 18 3486, ps 35 18 3481, ps 35 18 3470, ps 35 18 3491, ps 35 18 3497, ps 35 18 3497, ps 35 18 3494, ps 35 18 3501, ps 35 18 3507, ps 35 18 3507, ps 35 18 3504, ps 35 18 3511, ps 35 18 3516, ps 35 18 3516, ps 35 18 3526, ps 35 18 3526, ps 35 18 3530, ps 35 18 3525, ps 35 18 3514, ps 35 18 3535, ps 35 18 3541, ps 35 18 3541, ps 35 18 3538, ps 35 18 3545, ps 35 18 3551, ps 35 18 3551, ps 35 18 3548, ps 35 18 3555, ps 35 18 3560, ps 35 18 3560, ps 35 18 3570, ps 35 18 3570, ps 35 18 3574, ps 35 18 3569, ps 35 18 3558, ps 35 18 3579, ps 35 18 3585, ps 35 18 3585, ps 35 18 3582, ps 35 18 3589, ps 35 18 3594, ps 35 18 3594, ps 35 18 3604, ps 35 18 3604, ps 35 18 3608, ps 35 18 3603, ps 35 18 3592, ps 35 18 3622],
  [ps 35 33 3631, ps 35 33 3637, ps 35 33 3637, ps 35 33 3634, ps 35 33 3641, ps 35 33 3646, ps 35 33 3646, ps 35 33 3656, ps 35 33 3656, ps 35 33 3660, ps 35 33 3655, ps 35 33 3644, ps 35 33 3665, ps 35 33 3671, ps 35 33 3671, ps 35 33 3668, ps 35 33 3675, ps 35 33 3680, ps 35 33 3680, ps 35 33 3690, ps 35 33 3690, ps 35 33 3694, ps 35 33 3689, ps 35 33 3678, ps 35 33 3699, ps 35 33 3705, ps 35 33 3705, ps 35 33 3702, ps 35 33 3709, ps 35 33 3714, ps 35 33 3714, ps 35 33 3724, ps 35 33 3724, ps 35 33 3728, ps 35 33 3723, ps 35 33 3712, ps 35 33 3733, ps 35 33 3739, ps 35 33 3739, ps 35 33 3736, ps 35 33 3743, ps 35 33 3749, ps 35 33 3749, ps 35 33 3746, ps 35 33 3753, ps 35 33 3758, ps 35 33 3758, ps 35 33 3768, ps 35 33 3768, ps 35 33 3772, ps 35 33 3767, ps 35 33 3756, ps 35 33 3777, ps 35 33 3783, ps 35 33 3783, ps 35 33 3780, ps 35 33 3787, ps 35 33 3793, ps 35 33 3793, ps 35 33 3790, ps 35 33 3797, ps 35 33 3802, ps 35 33 3802, ps 35 33 3812, ps 35 33 3812, ps 35 33 3816, ps 35 33 3811, ps 35 33 3800, ps 35 33 3821, ps 35 33 3827, ps 35 33 3827, ps 35 33 3824, ps 35 33 3831, ps 35 33 3836, ps 35 33 3836, ps 35 33 3846, ps 35 33 3846, ps 35 33 3850, ps 35 33 3845, ps 35 33 3834, ps 35 33 3864]
]

/-- The positions of round `r`. -/
def rpos (r : Nat) (i : Nat) : SrcPos := ((rposs.getD r []).getD i default)

/-- The body's statements (`c/src/siphash13_stdint.c`, lines 27–36). -/
def stmts : List Stmt := [
  initXor "v0" "k0" 8317987319222330741 (ps 27 17 2408) (ps 27 17 2408) (ps 27 17 2408) (ps 27 22 2413) (ps 27 20 2411) (ps 27 20 2411),
  initXor "v1" "k1" 7237128888997146477 (ps 28 17 2452) (ps 28 17 2452) (ps 28 17 2452) (ps 28 22 2457) (ps 28 20 2455) (ps 28 20 2455),
  initXor "v2" "k0" 7816392313619706465 (ps 29 17 2496) (ps 29 17 2496) (ps 29 17 2496) (ps 29 22 2501) (ps 29 20 2499) (ps 29 20 2499),
  initXor "v3" "k1" 8387220255154660723 (ps 30 17 2540) (ps 30 17 2540) (ps 30 17 2540) (ps 30 22 2545) (ps 30 20 2543) (ps 30 20 2543),
  initB (ps 31 26 2593) (ps 31 26 2593) (ps 31 31 2598) (ps 31 28 2595),
  cmpV .bitXor "v3" "m" (ps 32 3 2604) (ps 32 9 2610) (ps 32 9 2610) (ps 32 6 2607),
  roundS (rpos 0),
  cmpV .bitXor "v0" "m" (ps 32 27 2855) (ps 32 33 2861) (ps 32 33 2861) (ps 32 30 2858),
  cmpV .bitXor "v3" "b" (ps 33 3 2866) (ps 33 9 2872) (ps 33 9 2872) (ps 33 6 2869),
  roundS (rpos 1),
  cmpV .bitXor "v0" "b" (ps 33 27 3117) (ps 33 33 3123) (ps 33 33 3123) (ps 33 30 3120),
  cmpFF (ps 34 3 3128) (ps 34 9 3134) (ps 34 9 3134) (ps 34 6 3131),
  roundS (rpos 2),
  roundS (rpos 3),
  roundS (rpos 4),
  retS (ps 36 10 3877) (ps 36 10 3877) (ps 36 15 3882) (ps 36 15 3882) (ps 36 13 3880) (ps 36 20 3887) (ps 36 20 3887) (ps 36 18 3885) (ps 36 25 3892) (ps 36 25 3892) (ps 36 23 3890)
]

def lvK0 : LocalVar := { name := "k0", source := "k0", type := u64, align := 8, loc := ps 26 34 2361 }
def lvK1 : LocalVar := { name := "k1", source := "k1", type := u64, align := 8, loc := ps 26 47 2374 }
def lvM : LocalVar := { name := "m", source := "m", type := u64, align := 8, loc := ps 26 60 2387 }
def lvV0 : LocalVar := { name := "v0", source := "v0", type := u64, align := 8, loc := ps 27 12 2403 }
def lvV1 : LocalVar := { name := "v1", source := "v1", type := u64, align := 8, loc := ps 28 12 2447 }
def lvV2 : LocalVar := { name := "v2", source := "v2", type := u64, align := 8, loc := ps 29 12 2491 }
def lvV3 : LocalVar := { name := "v3", source := "v3", type := u64, align := 8, loc := ps 30 12 2535 }
def lvBB : LocalVar := { name := "b", source := "b", type := u64, align := 8, loc := ps 31 12 2579 }

def bodyStmt : Stmt := .block #["v0", "v1", "v2", "v3", "b"] stmts.toArray

def fBody : FunctionBody :=
  { params := #[{ var := lvK0, incoming := u64, fenvAccess := false }, { var := lvK1, incoming := u64, fenvAccess := false },
      { var := lvM, incoming := u64, fenvAccess := false }],
    locals := #[lvV0, lvV1, lvV2, lvV3, lvBB], knr := false, body := bodyStmt }

def fType : FunType := .mk u64 [u64, u64, u64] false true

def fSym : Sym := ⟨none, "lffi_siphash13"⟩

/-- The unit's two functions. -/
def dR : FunctionDecl := prog.functions[0]!
def dF : FunctionDecl := prog.functions[1]!

-- They are `lffi_rotl` (static) and `lffi_siphash13`, with these bodies, types and linkages.
#guard prog.functions.size == 2
#guard prog.globals.size == 0
#guard (dR.body == some rBody, dR.type == rotlFT, dR.linkage == .internal, dR.noreturn,
  dR.symbol == "lffi_rotl") == (true, true, true, false, true)
#guard (dF.body == some fBody, dF.type == fType, dF.linkage == .external, dF.definition == .external, dF.noreturn,
  dF.symbol == "lffi_siphash13") == (true, true, true, true, false, true)

end LffiBridge.Examples.SipHash
