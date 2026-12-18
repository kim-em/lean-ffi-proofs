/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lake
open Lake DSL

/-! The `c` package (PLAN.md, *The packages*, `c`): `core`'s model, read
against C that `lean-c-frontend` freezes with `include_c`. -/

package leanffi_c where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩]

-- The sibling package, in this repository.
require leanffi_core from "../core"

-- At lean-c-frontend #299 (main, the commit `verified_extern` is to take too:
-- the minimal `<math.h>` of the manifest's `minimalMath`; after #291, the
-- header cache's aliases; #284, the predefined-macro set in the records;
-- #272, `inline_c`; #271, the header cache, the frontend's headers on disk,
-- the manifest locator; and #270, the checker in the kernel in parts), 11
-- commits after the commit lean-verified-c-compiler pins (f8a2f9da, its
-- #526); the pins are made equal before `c` requires the compiler
-- (STATUS.md, *Open items*).
require LeanCFrontend from git
  "https://github.com/kim-em/lean-c-frontend" @ "85c8b066b3598ca96f402f91e8918f3017924bf5"

/-- The header lock (PLAN.md, *The packages*, `c`, *Header lock*; the
frontend's docs/INTERFACE.md, *Embedding C in Lean*, *Rebuilds*): the
replay of every expected record of `csrc/lean.json`. Its trace is the
digest `lean-cfront-embed check` prints, over the manifest, the records,
every lookup (misses included), the raw bytes of every recorded file and
every query, so a header that changes, or one that appears earlier in the
search list, rebuilds the modules that use `include_c`, which then report
the drift. It runs in this package's directory, with Lake's toolchain for
the toolchain roots. A relative `CFRONTEND_ROOTS` (lean-c-frontend #252: the
machine's roots file) is passed on resolved against Lake's working
directory, where `include_c` resolves it, not against this package's. -/
target cRecords : Unit := do
  let some exe ← findLeanExe? `«lean-cfront-embed» | error "lean-cfront-embed not found"
  let job ← exe.exe.fetch
  let sysroot ← getLeanSysroot
  let dir : System.FilePath := __dir__
  job.mapM fun path => do
    let args := #["check", "--sysroot", sysroot.toString, "csrc/lean.json"]
    let env ← match ← IO.getEnv "CFRONTEND_ROOTS" with
      | some r =>
        if r.isEmpty || (System.FilePath.mk r).isAbsolute then pure #[]
        else pure #[("CFRONTEND_ROOTS", some ((← IO.currentDir) / r).toString)]
      | none => pure #[]
    let out ← captureProc { cmd := path.toString, args, cwd := dir, env }
    setTrace (.ofHash (pureHash out) "cfrontend records")

/-- The library: the fixtures frozen by `include_c`, with their Lean
definitions. -/
@[default_target]
lean_lib LeanFFIC where
  extraDepTargets := #[`cRecords]

/-- Build-time tests (`#guard`, `example`, theorems) of the frozen ASTs,
their `WellTyped` included, and the Lean definitions. -/
lean_lib LeanFFICTests where
  srcDir := "tests"
  roots := #[`LeanFFICTests]

/-- The axiom check of `LeanFFIC` and its tests (`scripts/check.sh`). -/
lean_lib CChecks where
  srcDir := "checks"
  roots := #[`CheckAxiomsC]
  leanOptions := #[⟨`warningAsError, false⟩]

/-- The run of the fixtures' C, compiled by the host's C compiler
(`scripts/c-fixtures.sh`), against the Lean definitions. -/
lean_exe scalarcheck where
  root := `ScalarCheck
  srcDir := "tests"
