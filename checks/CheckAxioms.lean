/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests
import AxiomCheck

/-! The axiom check of `core`'s library and tests (`scripts/check.sh`). -/

#check_axioms_under LeanObjectModel
#check_axioms_under LeanObjectModelTests
