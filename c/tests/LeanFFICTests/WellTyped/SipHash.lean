/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICTests.WellTyped.SipHash.Part0
import LeanFFICTests.WellTyped.SipHash.Part1
import LeanFFICTests.WellTyped.SipHash.Part2
import LeanFFICTests.WellTyped.SipHash.Part3
import LeanFFICTests.WellTyped.SipHash.Part4
import LeanFFICTests.WellTyped.SipHash.Part5

/-! `LeanFFIC.Fixtures.SipHash.unit` (`csrc/src/siphash13.c`) is well typed,
from its parts (`LeanFFICTests.WellTyped`). -/

namespace LeanFFICTests.WellTyped.SipHash

open LeanCFrontend.Check

local notation "P" => LeanFFIC.Fixtures.SipHash.unit.elaborated.program

/-- `LeanFFIC.Fixtures.SipHash.unit` (`csrc/src/siphash13.c`) is well typed. -/
theorem wellTyped : WellTyped .x86_64_linux P :=
  wellTyped_of_parts Part0.facts Part0.globals
    (Part0.functions <| Part1.functions <| Part2.functions <|
      Part3.functions <| Part4.functions <| Part5.functions <|
      functionsFrom_done (by decide +kernel))
    (sharedGlobalsFrom_done (by decide +kernel))
    (sharedFunctionsFrom_done (by decide +kernel))

end LeanFFICTests.WellTyped.SipHash
