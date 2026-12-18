/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.SipHash
import LeanCFrontend.Check.Parts

/-! Part 3 of the proof that `LeanFFIC.Fixtures.SipHash.unit`
(`csrc/src/siphash13.c`) is well typed (`LeanFFICTests.WellTyped`): its
functions 768 to 1023, in chunks of 32, each a `decide +kernel`. -/

namespace LeanFFICTests.WellTyped.SipHash.Part3

open LeanCFrontend.Check

local notation "P" => LeanFFIC.Fixtures.SipHash.unit.elaborated.program

theorem f24 : checkFunctionsFrom .x86_64_linux P 768 32 = true := by
  decide +kernel

theorem f25 : checkFunctionsFrom .x86_64_linux P 800 32 = true := by
  decide +kernel

theorem f26 : checkFunctionsFrom .x86_64_linux P 832 32 = true := by
  decide +kernel

theorem f27 : checkFunctionsFrom .x86_64_linux P 864 32 = true := by
  decide +kernel

theorem f28 : checkFunctionsFrom .x86_64_linux P 896 32 = true := by
  decide +kernel

theorem f29 : checkFunctionsFrom .x86_64_linux P 928 32 = true := by
  decide +kernel

theorem f30 : checkFunctionsFrom .x86_64_linux P 960 32 = true := by
  decide +kernel

theorem f31 : checkFunctionsFrom .x86_64_linux P 992 32 = true := by
  decide +kernel

/-- The functions from 768 on are well typed if those from 1024 on are. -/
theorem functions (h : FunctionsFrom .x86_64_linux P 1024) :
    FunctionsFrom .x86_64_linux P 768 :=
  functionsFrom_step f24 <|
    functionsFrom_step f25 <|
    functionsFrom_step f26 <|
    functionsFrom_step f27 <|
    functionsFrom_step f28 <|
    functionsFrom_step f29 <|
    functionsFrom_step f30 <|
    functionsFrom_step f31 h

end LeanFFICTests.WellTyped.SipHash.Part3
