/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.SipHash
import LeanCFrontend.Check.Parts

/-! Part 1 of the proof that `LeanFFIC.Fixtures.SipHash.unit`
(`csrc/src/siphash13.c`) is well typed (`LeanFFICTests.WellTyped`): its
functions 256 to 511, in chunks of 32, each a `decide +kernel`. -/

namespace LeanFFICTests.WellTyped.SipHash.Part1

open LeanCFrontend.Check

local notation "P" => LeanFFIC.Fixtures.SipHash.unit.elaborated.program

theorem f8 : checkFunctionsFrom .x86_64_linux P 256 32 = true := by
  decide +kernel

theorem f9 : checkFunctionsFrom .x86_64_linux P 288 32 = true := by
  decide +kernel

theorem f10 : checkFunctionsFrom .x86_64_linux P 320 32 = true := by
  decide +kernel

theorem f11 : checkFunctionsFrom .x86_64_linux P 352 32 = true := by
  decide +kernel

theorem f12 : checkFunctionsFrom .x86_64_linux P 384 32 = true := by
  decide +kernel

theorem f13 : checkFunctionsFrom .x86_64_linux P 416 32 = true := by
  decide +kernel

theorem f14 : checkFunctionsFrom .x86_64_linux P 448 32 = true := by
  decide +kernel

theorem f15 : checkFunctionsFrom .x86_64_linux P 480 32 = true := by
  decide +kernel

/-- The functions from 256 on are well typed if those from 512 on are. -/
theorem functions (h : FunctionsFrom .x86_64_linux P 512) :
    FunctionsFrom .x86_64_linux P 256 :=
  functionsFrom_step f8 <|
    functionsFrom_step f9 <|
    functionsFrom_step f10 <|
    functionsFrom_step f11 <|
    functionsFrom_step f12 <|
    functionsFrom_step f13 <|
    functionsFrom_step f14 <|
    functionsFrom_step f15 h

end LeanFFICTests.WellTyped.SipHash.Part1
