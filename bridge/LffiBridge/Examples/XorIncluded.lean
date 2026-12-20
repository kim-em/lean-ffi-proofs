/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`lffi_xor` from its C file through `include_c`, the way the lvcc
statements take a unit: the frontend's frozen program, the slice's
`prune`/`intake` (no rejections), and `VerifiedCC.Main.srcOf` at
`Target.x86_64_linux` (Correctness.lean). The proof is `Xor.xor_spec_at`
at the included unit's source positions.
-/
import LffiBridge.Examples.Xor
import LeanCFrontendEmbed
import LeanCFrontend.Check.Soundness
import VerifiedCCSpec.Correctness
import VerifiedCCSpec.Frontend.Slice

namespace LffiBridge.Examples.XorIncluded
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C LffiBridge.Examples.Xor

/-- The unit, frozen from `c/src/lffi_xor.c` (which includes `<stdint.h>`)
under the manifest `c/lffi.json`; refreshed by `lean-cfront-embed update`. -/
def unit : Embed.Included := include_c "lffi_xor.c" using "../../c/lffi.json"

/-- The program the statements take: the first slice of the frozen unit. -/
def prog : Ast.Program := (VerifiedCC.Frontend.Slice.intake (fun _ => false) unit.elaborated.program).1

-- The slice rejects nothing.
#guard (VerifiedCC.Frontend.Slice.intake (fun _ => false) unit.elaborated.program).2.isEmpty

/-- **The frozen program is well typed** (`LeanCImplements`'s `WellTyped`
conjunct, PLAN.md's `FrozenUnits.typed`): one kernel reduction of the
frontend's checker on the frozen literal (`decide +kernel`, no
`native_decide`). -/
theorem unit_wellTyped : Check.WellTyped Target.x86_64_linux unit.elaborated.program :=
  Check.wellTyped_of_isOk (by decide +kernel)

def opts : VerifiedCC.Compile.Opts :=
  { unitTag := "lffi_xor", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- The link of the one included unit, as `srcOf` builds it. -/
def LXc : Linked := VerifiedCC.Main.srcOf Target.x86_64_linux [(opts, prog)]

/-- The included unit's one function: its declaration as the frontend
records it (with its declaration sites, which the hand-built `xF` omits),
whose body is `xBodyAt` at the file's positions. -/
def dXc : FunctionDecl := prog.functions[0]!

theorem lffi_xor_included_spec (E : EnvSpec) : CImplements LXc E xSym xorSpec :=
  xor_spec_at "src/lffi_xor.c" 2195 [prog] _ E dXc rfl rfl rfl rfl rfl

end LffiBridge.Examples.XorIncluded
