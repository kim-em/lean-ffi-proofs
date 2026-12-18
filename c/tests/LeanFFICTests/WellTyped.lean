/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICTests.WellTyped.Fnv1a
import LeanFFICTests.WellTyped.SipHash
import LeanFFICTests.WellTyped.LeanH

/-!
# The frozen ASTs are well typed

Each unit `include_c` froze, the two fixtures and the `lean.h` smoke test,
is well typed (`LeanCFrontend.Check.WellTyped`, on the manifest's target
`x86_64-linux`): `wellTyped` in `LeanFFICTests.WellTyped.Fnv1a`, `SipHash`
and `LeanH`. PLAN.md (milestone 1) has `FrozenUnits` carry this evidence
at both levels.

The proofs are by kernel reduction of the frontend's checker on the frozen
literal (`decide +kernel`; no `native_decide`, and so no axiom beyond the
standard ones, `checks/CheckAxiomsC.lean`), in parts (lean-c-frontend
docs/INTERFACE.md, *Proofs by reduction*; `LeanCFrontend.Check.Parts`):
`checkProgramFacts` for the program as a whole, `checkGlobalsFrom` for its
objects, and `checkFunctionsFrom` for each chunk of 32 functions (each
unit has the 1503 functions of `lean.h` and the headers it includes, then
its own: 1503, 1504 and 1505 functions in all, so 47, 47 and 48 chunks), assembled by `wellTyped_of_parts`. One `decide +kernel` of the
whole checker (`Check.wellTyped_of_isOk`) also checks, but the kernel
keeps every reduction it caches until the declaration is checked, about
7.5 GB for a unit this size; a chunk of 32 keeps at most about 0.7 GiB
above the imports. Each unit's chunks are in
six modules (`Part0` to `Part5`, eight chunks each but the last,
`Part5`, which has the rest, `Part0` with the facts and the objects), which Lake builds in parallel; each `Part` proves
that its functions are well typed if those after it are, and the unit's
module chains them. A chunk with an ill-typed function, or one that does
not reduce, fails the build (the kernel's "application type mismatch" or
`decide`'s "failed to reduce").
-/
