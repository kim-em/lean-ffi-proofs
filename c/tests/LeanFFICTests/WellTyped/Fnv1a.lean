/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICTests.WellTyped.Fnv1a.Part0
import LeanFFICTests.WellTyped.Fnv1a.Part1
import LeanFFICTests.WellTyped.Fnv1a.Part2
import LeanFFICTests.WellTyped.Fnv1a.Part3
import LeanFFICTests.WellTyped.Fnv1a.Part4
import LeanFFICTests.WellTyped.Fnv1a.Part5

/-! `LeanFFIC.Fixtures.Fnv1a.unit` (`csrc/src/fnv1a.c`) is well typed, from
its parts (`LeanFFICTests.WellTyped`). -/

namespace LeanFFICTests.WellTyped.Fnv1a

open LeanCFrontend.Check

local notation "P" => LeanFFIC.Fixtures.Fnv1a.unit.elaborated.program

/-- `LeanFFIC.Fixtures.Fnv1a.unit` (`csrc/src/fnv1a.c`) is well typed. -/
theorem wellTyped : WellTyped .x86_64_linux P :=
  wellTyped_of_parts Part0.facts Part0.globals
    (Part0.functions <| Part1.functions <| Part2.functions <|
      Part3.functions <| Part4.functions <| Part5.functions <|
      functionsFrom_done (by decide +kernel))
    (sharedGlobalsFrom_done (by decide +kernel))
    (sharedFunctionsFrom_done (by decide +kernel))

end LeanFFICTests.WellTyped.Fnv1a
