/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
The axiom check and the environment half of the forbidden-construct audit
(PLAN.md, *Proofs*, *CI*).

Usage: `lake env lean --run ../scripts/CheckAxioms.lean ROOT PREFIX...`,
run from a package directory. It imports the module `ROOT`, and for every
constant declared in a module whose name starts with one of the
`PREFIX`es it checks that:
- the constant is not an `axiom` and not `opaque`;
- it carries neither `@[extern]` nor `@[implemented_by]`;
- it depends on no axiom except `propext`, `Classical.choice` and
  `Quot.sound` (`#print axioms`).

It prints the number of constants checked, and exits with 1 on any
failure, or if it checked none.
-/

open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main (args : List String) : IO UInt32 := do
  let root :: prefixes@(_ :: _) := args
    | IO.eprintln "usage: CheckAxioms ROOT PREFIX..."; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root.toName }] {} (loadExts := true)
  let prefixes := prefixes.map String.toName
  let ours (m : Name) := prefixes.any (·.isPrefixOf m)
  let mut bad := 0
  let mut checked := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless ours m do continue
    if n.isInternalDetail && !(ci matches .thmInfo _) then continue
    checked := checked + 1
    match ci with
    | .axiomInfo _ => IO.eprintln s!"{n}: an axiom, in {m}"; bad := bad + 1
    | .opaqueInfo _ => IO.eprintln s!"{n}: opaque, in {m}"; bad := bad + 1
    | _ => pure ()
    if (externAttr.getParam? env n).isSome then
      IO.eprintln s!"{n}: @[extern], in {m}"; bad := bad + 1
    -- Lean generates `@[implemented_by]` on an inductive's `ctorIdx`,
    -- pointing below it; only a project-written one is forbidden.
    if let some impl := Compiler.implementedByAttr.getParam? env n then
      unless n.getString! == "ctorIdx" && n.isPrefixOf impl do
       IO.eprintln s!"{n}: @[implemented_by {impl}], in {m}"; bad := bad + 1
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
      { fileName := "<check-axioms>", fileMap := default } { env }
    for a in axs do
      unless standardAxioms.contains a do
        IO.eprintln s!"{n}: depends on the axiom {a}"; bad := bad + 1
  IO.println s!"check-axioms: {checked} constants checked under {prefixes}, {bad} failures"
  return if bad == 0 && checked > 0 then 0 else 1
