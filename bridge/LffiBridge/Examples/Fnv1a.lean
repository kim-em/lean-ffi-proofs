/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`lffi_fnv1a_word`, the FNV-1a hash of the eight bytes of a word (the
fixture `c/csrc/src/fnv1a.c`): the unit `include_c` freezes from the
bridge's lean.h-free copy `c/src/fnv1a_stdint.c`, its AST, and the Lean
function it computes.
-/
import LeanCFrontendEmbed
import LeanCFrontend.Check.Soundness
import VerifiedCCSpec.Correctness
import VerifiedCCSpec.Frontend.Slice

namespace LffiBridge.Examples.Fnv1a

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### The Lean function

A copy of `LeanFFIC.Fixtures.Fnv1a` (`c/LeanFFIC/Fixtures/Fnv1a.lean`),
which the bridge cannot import. -/

def offsetBasis : UInt64 := 0xcbf29ce484222325
def prime : UInt64 := 0x100000001b3
def step (h : UInt64) (b : UInt8) : UInt64 := (h ^^^ b.toUInt64) * prime
def fnv1a (bs : List UInt8) : UInt64 := bs.foldl step offsetBasis
def wordBytes (w : UInt64) : List UInt8 := (List.range 8).map fun i => (w >>> (8 * i.toUInt64)).toUInt8
def fnv1aWord (w : UInt64) : UInt64 := fnv1a (wordBytes w)

/-- The `i`th byte of `w`, least significant first. -/
def byteAt (w : UInt64) (i : Nat) : UInt8 := (w >>> (8 * i.toUInt64)).toUInt8

/-- The hash of the first `j` bytes of `w`. -/
def hashAt (w : UInt64) (j : Nat) : UInt64 := ((List.range j).map (byteAt w)).foldl step offsetBasis

theorem hashAt_succ (w : UInt64) (j : Nat) : hashAt w (j + 1) = step (hashAt w j) (byteAt w j) := by
  simp [hashAt, List.range_succ, List.foldl_append]

theorem hashAt_eight (w : UInt64) : hashAt w 8 = fnv1aWord w := rfl

/-! ### The unit -/

/-- The unit, frozen from `c/src/fnv1a_stdint.c` (which includes
`<stdint.h>`) under the manifest `c/lffi.json`; refreshed by
`lean-cfront-embed update`. -/
def unit : Embed.Included := include_c "fnv1a_stdint.c" using "../../c/lffi.json"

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

/-! ### Its AST -/

def ps (l c o : Nat) : SrcPos := { file := "src/fnv1a_stdint.c", line := l, col := c, offset := o }

def u64 : QualType := .mk (.int .ulong) {} (some "uint64_t")
def ulong : QualType := .mk (.int .ulong) {} none
def ullong : QualType := .mk (.int .ullong) {} none
def tInt : QualType := .mk (.int .int) {} none

def var (x : String) (t : QualType) (p : SrcPos) : Expr := .mk (.var (.local x)) t .lvalue p
def rd (x : String) (t : QualType) (p : SrcPos) : Expr := .mk (.conv .lvalue (var x t p) false false) t .rvalue p

def lvW : LocalVar := { name := "w", source := "w", type := u64, align := 8, loc := ps 14 35 2240 }
def lvH : LocalVar := { name := "h", source := "h", type := u64, align := 8, loc := ps 15 12 2256 }
def lvI : LocalVar := { name := "i", source := "i", type := tInt, align := 4, loc := ps 16 12 2294 }

/-- `0xcbf29ce484222325ULL`, converted to `uint64_t`. -/
def initH : Expr :=
  .mk (.conv .assign (.mk (.intConst 14695981039346656037) ullong .rvalue (ps 15 16 2260)) false false) ulong .rvalue
    (ps 15 16 2260)
def initI : Expr := .mk (.intConst 0) tInt .rvalue (ps 16 16 2298)
/-- `i < 8`. -/
def condE : Expr :=
  .mk (.cmp .lt (.signed 32) (rd "i" tInt (ps 16 19 2301)) (.mk (.intConst 8) tInt .rvalue (ps 16 23 2305)) false) tInt
    .rvalue (ps 16 21 2303)
/-- `i++`. -/
def incI : Expr := .mk (.incDec false true (var "i" tInt (ps 16 26 2308)) (.signed 32) tInt false) tInt .rvalue (ps 16 27 2309)
/-- `8 * i`. -/
def mulIE : Expr :=
  .mk (.arith .mul (.signed 32) (.mk (.intConst 8) tInt .rvalue (ps 17 17 2331)) (rd "i" tInt (ps 17 21 2335)) false)
    tInt .rvalue (ps 17 19 2333)
/-- `w >> (8 * i)`. -/
def shiftE : Expr := .mk (.arith .shr (.unsigned 64) (rd "w" u64 (ps 17 11 2325)) mulIE false) u64 .rvalue (ps 17 13 2327)
/-- `0xff`, converted to `uint64_t`. -/
def c255E : Expr :=
  .mk (.conv .usualArith (.mk (.intConst 255) tInt .rvalue (ps 17 27 2341)) false false) ulong .rvalue (ps 17 27 2341)
/-- `(w >> (8 * i)) & 0xff`. -/
def byteE : Expr := .mk (.arith .bitAnd (.unsigned 64) shiftE c255E false) ulong .rvalue (ps 17 25 2339)
/-- `h ^= (w >> (8 * i)) & 0xff`. -/
def xorE : Expr :=
  .mk (.compoundAssign .bitXor (.unsigned 64) (var "h" u64 (ps 17 5 2319)) byteE ulong .usualArith .assign false) ulong
    .rvalue (ps 17 7 2321)
/-- `h *= 0x100000001b3ULL`. -/
def mulE : Expr :=
  .mk (.compoundAssign .mul (.unsigned 64) (var "h" u64 (ps 18 5 2351))
    (.mk (.intConst 1099511628211) ullong .rvalue (ps 18 10 2356)) ullong .usualArith .assign false) ulong .rvalue
    (ps 18 7 2353)
def loopBody : Stmt := .block #[] #[.expr xorE, .expr mulE]
def loop : Stmt := .for (some condE) (some incI) loopBody (.decl #["i"])
def retE : Expr := rd "h" u64 (ps 20 10 2387)
def bodyStmt : Stmt :=
  .block #["h"] #[.init "h" #[.store #[] initH], .block #["i"] #[.init "i" #[.store #[] initI], loop], .ret (some retE)]

def fBody : FunctionBody :=
  { params := #[{ var := lvW, incoming := u64, fenvAccess := false }], locals := #[lvH, lvI], knr := false,
    body := bodyStmt }

def fType : FunType := .mk u64 [u64] false true

def fSym : Sym := ⟨none, "lffi_fnv1a_word"⟩

/-- The included unit's one function. -/
def dF : FunctionDecl := prog.functions[0]!

-- It is the unit's one function, with this body, type and linkage.
#guard prog.functions.size == 1
#guard (dF.body == some fBody, dF.type == fType, dF.linkage == .external, dF.definition == .external, dF.noreturn,
  dF.symbol == "lffi_fnv1a_word") == (true, true, true, true, false, true)

end LffiBridge.Examples.Fnv1a
