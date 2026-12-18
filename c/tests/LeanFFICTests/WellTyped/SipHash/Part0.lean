/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.SipHash
import LeanCFrontend.Check.Parts

/-! Part 0 of the proof that `LeanFFIC.Fixtures.SipHash.unit`
(`csrc/src/siphash13.c`) is well typed (`LeanFFICTests.WellTyped`): the
facts about the program as a whole, its objects, and its functions 0 to
255, in chunks of 32, each a `decide +kernel`. -/

namespace LeanFFICTests.WellTyped.SipHash.Part0

open LeanCFrontend.Check

local notation "P" => LeanFFIC.Fixtures.SipHash.unit.elaborated.program

theorem facts : checkProgramFacts .x86_64_linux P = true := by decide +kernel

theorem g0 : checkGlobalsFrom .x86_64_linux P 0 32 = true := by decide +kernel

/-- Every object of the program is well typed. -/
theorem globals : GlobalsFrom .x86_64_linux P 0 :=
  globalsFrom_step g0 (globalsFrom_done (by decide +kernel))

theorem f0 : checkFunctionsFrom .x86_64_linux P 0 32 = true := by
  decide +kernel

theorem f1 : checkFunctionsFrom .x86_64_linux P 32 32 = true := by
  decide +kernel

theorem f2 : checkFunctionsFrom .x86_64_linux P 64 32 = true := by
  decide +kernel

theorem f3 : checkFunctionsFrom .x86_64_linux P 96 32 = true := by
  decide +kernel

theorem f4 : checkFunctionsFrom .x86_64_linux P 128 32 = true := by
  decide +kernel

theorem f5 : checkFunctionsFrom .x86_64_linux P 160 32 = true := by
  decide +kernel

theorem f6 : checkFunctionsFrom .x86_64_linux P 192 32 = true := by
  decide +kernel

theorem f7 : checkFunctionsFrom .x86_64_linux P 224 32 = true := by
  decide +kernel

/-- The functions from 0 on are well typed if those from 256 on are. -/
theorem functions (h : FunctionsFrom .x86_64_linux P 256) :
    FunctionsFrom .x86_64_linux P 0 :=
  functionsFrom_step f0 <|
    functionsFrom_step f1 <|
    functionsFrom_step f2 <|
    functionsFrom_step f3 <|
    functionsFrom_step f4 <|
    functionsFrom_step f5 <|
    functionsFrom_step f6 <|
    functionsFrom_step f7 h

end LeanFFICTests.WellTyped.SipHash.Part0
