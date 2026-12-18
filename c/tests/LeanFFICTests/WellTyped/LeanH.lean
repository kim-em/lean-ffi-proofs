/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICTests.WellTyped.LeanH.Part0
import LeanFFICTests.WellTyped.LeanH.Part1
import LeanFFICTests.WellTyped.LeanH.Part2
import LeanFFICTests.WellTyped.LeanH.Part3
import LeanFFICTests.WellTyped.LeanH.Part4
import LeanFFICTests.WellTyped.LeanH.Part5

/-! `LeanFFIC.leanH` (`csrc/src/lean_h.c`) is well typed, from its parts
(`LeanFFICTests.WellTyped`). -/

namespace LeanFFICTests.WellTyped.LeanH

open LeanCFrontend.Check

local notation "P" => LeanFFIC.leanH.elaborated.program

/-- `LeanFFIC.leanH` (`csrc/src/lean_h.c`) is well typed. -/
theorem wellTyped : WellTyped .x86_64_linux P :=
  wellTyped_of_parts Part0.facts Part0.globals
    (Part0.functions <| Part1.functions <| Part2.functions <|
      Part3.functions <| Part4.functions <| Part5.functions <|
      functionsFrom_done (by decide +kernel))
    (sharedGlobalsFrom_done (by decide +kernel))
    (sharedFunctionsFrom_done (by decide +kernel))

end LeanFFICTests.WellTyped.LeanH
