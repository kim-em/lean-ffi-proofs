/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.SipHash
import LeanCFrontend.Check.Parts

/-! Part 2 of the proof that `LeanFFIC.Fixtures.SipHash.unit`
(`csrc/src/siphash13.c`) is well typed (`LeanFFICTests.WellTyped`): its
functions 512 to 767, in chunks of 32, each a `decide +kernel`. -/

namespace LeanFFICTests.WellTyped.SipHash.Part2

open LeanCFrontend.Check

local notation "P" => LeanFFIC.Fixtures.SipHash.unit.elaborated.program

theorem f16 : checkFunctionsFrom .x86_64_linux P 512 32 = true := by
  decide +kernel

theorem f17 : checkFunctionsFrom .x86_64_linux P 544 32 = true := by
  decide +kernel

theorem f18 : checkFunctionsFrom .x86_64_linux P 576 32 = true := by
  decide +kernel

theorem f19 : checkFunctionsFrom .x86_64_linux P 608 32 = true := by
  decide +kernel

theorem f20 : checkFunctionsFrom .x86_64_linux P 640 32 = true := by
  decide +kernel

theorem f21 : checkFunctionsFrom .x86_64_linux P 672 32 = true := by
  decide +kernel

theorem f22 : checkFunctionsFrom .x86_64_linux P 704 32 = true := by
  decide +kernel

theorem f23 : checkFunctionsFrom .x86_64_linux P 736 32 = true := by
  decide +kernel

/-- The functions from 512 on are well typed if those from 768 on are. -/
theorem functions (h : FunctionsFrom .x86_64_linux P 768) :
    FunctionsFrom .x86_64_linux P 512 :=
  functionsFrom_step f16 <|
    functionsFrom_step f17 <|
    functionsFrom_step f18 <|
    functionsFrom_step f19 <|
    functionsFrom_step f20 <|
    functionsFrom_step f21 <|
    functionsFrom_step f22 <|
    functionsFrom_step f23 h

end LeanFFICTests.WellTyped.SipHash.Part2
