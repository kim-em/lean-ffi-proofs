/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.SipHash
import LeanCFrontend.Check.Parts

/-! Part 5 of the proof that `LeanFFIC.Fixtures.SipHash.unit`
(`csrc/src/siphash13.c`) is well typed (`LeanFFICTests.WellTyped`): its
functions 1280 to 1535, in chunks of 32, each a `decide +kernel`. -/

namespace LeanFFICTests.WellTyped.SipHash.Part5

open LeanCFrontend.Check

local notation "P" => LeanFFIC.Fixtures.SipHash.unit.elaborated.program

theorem f40 : checkFunctionsFrom .x86_64_linux P 1280 32 = true := by
  decide +kernel

theorem f41 : checkFunctionsFrom .x86_64_linux P 1312 32 = true := by
  decide +kernel

theorem f42 : checkFunctionsFrom .x86_64_linux P 1344 32 = true := by
  decide +kernel

theorem f43 : checkFunctionsFrom .x86_64_linux P 1376 32 = true := by
  decide +kernel

theorem f44 : checkFunctionsFrom .x86_64_linux P 1408 32 = true := by
  decide +kernel

theorem f45 : checkFunctionsFrom .x86_64_linux P 1440 32 = true := by
  decide +kernel

theorem f46 : checkFunctionsFrom .x86_64_linux P 1472 32 = true := by
  decide +kernel

theorem f47 : checkFunctionsFrom .x86_64_linux P 1504 32 = true := by
  decide +kernel

/-- The functions from 1280 on are well typed if those from 1536 on are. -/
theorem functions (h : FunctionsFrom .x86_64_linux P 1536) :
    FunctionsFrom .x86_64_linux P 1280 :=
  functionsFrom_step f40 <|
    functionsFrom_step f41 <|
    functionsFrom_step f42 <|
    functionsFrom_step f43 <|
    functionsFrom_step f44 <|
    functionsFrom_step f45 <|
    functionsFrom_step f46 <|
    functionsFrom_step f47 h

end LeanFFICTests.WellTyped.SipHash.Part5
