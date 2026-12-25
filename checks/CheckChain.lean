/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import ChainCheck

/-! The compiled-chain check of the gcd row (docs/TRUST.md,
`scripts/check.sh`): the constants the Newton division, the reciprocal and
the Newton finish reach run their Lean definitions, except exactly the
primitives the row's allowlist names. Elaborated from the repository root,
which `docs/TRUST.md` is relative to. -/

#check_compiled_chain Lean.Runtime.Big.divModNewton Lean.Runtime.Big.recip
  Lean.Runtime.Big.newtonFinish allow_from "docs/TRUST.md"
