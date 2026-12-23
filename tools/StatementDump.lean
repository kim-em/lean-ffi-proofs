/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
Prints, one per line and sorted, every constant a module declares (internal
names excluded: auxiliary proofs and matchers): its name, its kind, its
elaborated type, and for a definition (not a theorem) its value, binder
names erased (`canon`). Two trees'
dumps compare what a proof-only change must keep: every constant of the old
dump appears in the new one with the same line (`scripts/check_statements.py`).

Usage: `lake env lean --run tools/StatementDump.lean <Module> > dump.txt`
-/

open Lean

/-- Binder names erased: two elaborations of one statement differ in the
hygienic names they give binders (a structure update's `__src`), which
the kernel ignores. -/
partial def canon : Expr → Expr
  | .forallE _ t b bi => .forallE `x (canon t) (canon b) bi
  | .lam _ t b bi => .lam `x (canon t) (canon b) bi
  | .letE _ t v b nd => .letE `x (canon t) (canon v) (canon b) nd
  | .app f a => .app (canon f) (canon a)
  | .mdata m e => .mdata m (canon e)
  | .proj s i e => .proj s i (canon e)
  | e => e

def kindAndValue : ConstantInfo → String × Option Expr
  | .axiomInfo _ => ("axiom", none)
  | .defnInfo d => ("def", some d.value)
  | .thmInfo _ => ("theorem", none)
  | .opaqueInfo d => ("opaque", some d.value)
  | .quotInfo _ => ("quot", none)
  | .inductInfo _ => ("inductive", none)
  | .ctorInfo _ => ("ctor", none)
  | .recInfo _ => ("rec", none)

def main (args : List String) : IO UInt32 := do
  let some modStr := args.head? | IO.eprintln "usage: StatementDump <Module>"; return 2
  let mod := modStr.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod }] {}
  let some idx := env.getModuleIdx? mod | IO.eprintln s!"module {mod} not found"; return 2
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    if env.getModuleIdxFor? n != some idx then continue
    if n.isInternal then continue
    let (k, v) := kindAndValue ci
    let vs := match v with
      | some e => s!" := {canon e}"
      | none => ""
    lines := lines.push s!"{n} [{k}] : {canon ci.type}{vs}"
  for l in lines.qsort (· < ·) do
    IO.println l
  return 0
