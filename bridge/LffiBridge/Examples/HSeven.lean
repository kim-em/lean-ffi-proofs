/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`h_seven` (`VerifiedCC/C/SemTestsCallSpec.lean`), reproved through the bridge.
-/
import LffiBridge.Bridge
import VerifiedCC.C.SemTestsCallSpec

namespace LffiBridge.Examples

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR2 VerifiedCC.C.SemTestsCallSpec

/-- **`int h() { return 7; }` implements `retSpec seven`**, through the bridge. -/
theorem h_seven' : CImplements LH EnvSpec.any hSym (retSpec seven) := by
  refine cImplements_of_exec_ret (n := 4) rfl rfl ⟨h_not_noreturn, _, rfl, rfl⟩ ?_
  intro stk m log fa args ops m₁ m₂ vs a' m₃ bs _ _ _ _ _ _ hb
  cases hb
  exact exec_ret (x := 7) rfl (.done ⟨7, _, rfl, rfl, fun _ => rfl⟩)

end LffiBridge.Examples
