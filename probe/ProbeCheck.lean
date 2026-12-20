/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import AuditProbe
import AxiomCheck

/-! Self-test of the axiom check: this module must fail to build, with an
error for each probe (`scripts/check.sh`). -/

#check_axioms_under AuditProbe
