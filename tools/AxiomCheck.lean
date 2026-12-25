/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
# The axiom check

`#check_axioms_under P₁ P₂ ...` (PLAN.md, *Proofs*, *CI*) checks every
constant declared in a module whose name starts with one of the `Pᵢ`:
- it is not an `axiom` and not `opaque`;
- it carries neither `@[extern]` nor `@[implemented_by]` (except the
  `@[implemented_by]` that Lean generates on an inductive's `ctorIdx`);
- it depends on no axiom except `propext`, `Classical.choice` and
  `Quot.sound` (`#print axioms`).

Each violation is an error, so the module running the command fails to
build; so does checking no constant. The summary names how many constants,
from how many modules, it checked (a module counted when one of its
constants is). It runs at elaboration time, inside
`lake build`, which makes every imported module available.
-/

open Lean Elab Command

namespace AxiomCheck

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#check_axioms_under " ps:ident+ : command => do
  let env ← getEnv
  let prefixes := ps.toList.map (·.getId)
  let ours (m : Name) := prefixes.any (·.isPrefixOf m)
  let mut bad : Nat := 0
  let mut checked : Nat := 0
  let mut visited : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless ours m do continue
    checked := checked + 1
    unless visited.contains m do visited := visited.push m
    match ci with
    | .axiomInfo _ => logError m!"{n}: an axiom, in {m}"; bad := bad + 1
    | .opaqueInfo _ => logError m!"{n}: opaque, in {m}"; bad := bad + 1
    | _ => pure ()
    if (externAttr.getParam? env n).isSome then
      logError m!"{n}: @[extern], in {m}"; bad := bad + 1
    if let some impl := Compiler.implementedByAttr.getParam? env n then
      unless n.getString! == "ctorIdx" && n.isPrefixOf impl do
        logError m!"{n}: @[implemented_by {impl}], in {m}"; bad := bad + 1
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless standardAxioms.contains a do
        logError m!"{n}: depends on the axiom {a}"; bad := bad + 1
  if checked == 0 then logError m!"check-axioms: no constants under {prefixes}"
  let modules := visited.size
  let modWord := if modules == 1 then "module" else "modules"
  logInfo m!"check-axioms: {checked} constants in {modules} {modWord} checked under {prefixes}, {bad} failures"

end AxiomCheck
