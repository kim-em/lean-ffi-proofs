/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests
import LeanObjectModelVerif.Init.Data.Nat.Big.Bits
import AxiomCheck

/-! The axiom check of the library, its tests and the copied big-number
proofs (`verif/`, `scripts/check.sh`). `Bits` imports the other five
copies, so all six modules are checked. -/

#check_axioms_under LeanObjectModel
#check_axioms_under LeanObjectModelTests
#check_axioms_under LeanObjectModelVerif
