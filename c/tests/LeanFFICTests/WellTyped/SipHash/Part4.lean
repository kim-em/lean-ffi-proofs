/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.SipHash
import LeanCFrontend.Check.Parts

/-! Part 4 of the proof that `LeanFFIC.Fixtures.SipHash.unit`
(`csrc/src/siphash13.c`) is well typed (`LeanFFICTests.WellTyped`): its
functions 1024 to 1279, in chunks of 32, each a `decide +kernel`. -/

namespace LeanFFICTests.WellTyped.SipHash.Part4

open LeanCFrontend.Check

local notation "P" => LeanFFIC.Fixtures.SipHash.unit.elaborated.program

theorem f32 : checkFunctionsFrom .x86_64_linux P 1024 32 = true := by
  decide +kernel

theorem f33 : checkFunctionsFrom .x86_64_linux P 1056 32 = true := by
  decide +kernel

theorem f34 : checkFunctionsFrom .x86_64_linux P 1088 32 = true := by
  decide +kernel

theorem f35 : checkFunctionsFrom .x86_64_linux P 1120 32 = true := by
  decide +kernel

theorem f36 : checkFunctionsFrom .x86_64_linux P 1152 32 = true := by
  decide +kernel

theorem f37 : checkFunctionsFrom .x86_64_linux P 1184 32 = true := by
  decide +kernel

theorem f38 : checkFunctionsFrom .x86_64_linux P 1216 32 = true := by
  decide +kernel

theorem f39 : checkFunctionsFrom .x86_64_linux P 1248 32 = true := by
  decide +kernel

/-- The functions from 1024 on are well typed if those from 1280 on are. -/
theorem functions (h : FunctionsFrom .x86_64_linux P 1280) :
    FunctionsFrom .x86_64_linux P 1024 :=
  functionsFrom_step f32 <|
    functionsFrom_step f33 <|
    functionsFrom_step f34 <|
    functionsFrom_step f35 <|
    functionsFrom_step f36 <|
    functionsFrom_step f37 <|
    functionsFrom_step f38 <|
    functionsFrom_step f39 h

end LeanFFICTests.WellTyped.SipHash.Part4
