/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Logic.Tactic

/-! Tests of `lffi_exec` on `do … while`: `do ; while (0);` runs its
body once and continues. -/

namespace LffiBridge.Examples.DoWhileTest

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic

def p0 : SrcPos := { file := "t.c", line := 1, col := 1, offset := 0 }
def tInt : QualType := .mk (.int .int) {} none
/-- The constant `0`. -/
def zero : Expr := .mk (.intConst 0) tInt .rvalue p0

/-- `do ; while (0);` reaches the statement after it (`lffi_exec`
closes the goal there by assumption). -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (h : Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt (.doWhile .null zero) k a stk m) := by
  lffi_exec

/-- The same by the rules, without the tactic. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (h : Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt (.doWhile .null zero) k a stk m) :=
  exec_do (exec_nullDo_zero (by simp [zero, pureVal]) h)

end LffiBridge.Examples.DoWhileTest
