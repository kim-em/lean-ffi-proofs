/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC
import LeanFFICTests
import AxiomCheck

/-! The axiom check of `c`'s library and tests (`scripts/check.sh`). -/

#check_axioms_under LeanFFIC
#check_axioms_under LeanFFICTests
