/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
# The compiled-chain check

`#check_compiled_chain r₁ r₂ ... allow_from "FILE"` (or `allow n₁ n₂ ...`)
walks the transitive closure of the constants the roots `rᵢ` reach: the
constants in each reached definition's (or `opaque`'s) kernel value, except
inside its proofs and types, which compilation erases; for a `partial`
definition, the value of the unsafe recursive version it compiles from. Inductive types,
constructors, recursors and quotients are leaves. Each reached constant
whose compiled code is not its Lean definition is *flagged*: it carries
`@[extern]` or `@[implemented_by]`, a `@[csimp]` theorem replaces it, or
it is an axiom. The walk does not descend into a flagged constant's own
value: through an `@[implemented_by]` or a `@[csimp]` it walks the
replacement the compiled code runs instead; an `@[extern]` or an axiom is
a leaf.

The check fails unless the flagged set is exactly the allowlist: every
flagged constant listed, every listed constant flagged. With `allow_from`,
the allowlist is read from `FILE` (docs/TRUST.md): the one line holding
the marker `compiled-chain allowlist, exactly {`, and between it and the
next `}` groups separated by `; `, each a label, `: ` and its names, each
in backticks, separated by `, `. Each violation is an
error, so the module running the command fails to build. The summary names
the roots, how many constants were reached and how many flagged.
-/

open Lean Elab Command

namespace ChainCheck

/-- Why a constant's compiled code is not its Lean definition, if it is not,
and the definition the compiled code runs instead, if Lean has one: an
`@[implemented_by]` replacement or a `@[csimp]` target. -/
def flagOf (env : Environment) (n : Name) : Option (String × Option Name) :=
  if (externAttr.getParam? env n).isSome then some ("@[extern]", none)
  else if let some impl := Compiler.implementedByAttr.getParam? env n then
    if n.getString! == "ctorIdx" && n.isPrefixOf impl then none
    else some (s!"@[implemented_by {impl}]", some impl)
  else if let some e := (Compiler.CSimp.ext.getState env).map.find? n then
    some (s!"@[csimp] {e.thmName} (to {e.toDeclName})", some e.toDeclName)
  else none

/-- The constants a value's compiled code may call: the constants in it,
except inside its proofs and types, which compilation erases. -/
partial def callees (e : Expr) : MetaM (Array Name) := do
  let acc ← go e |>.run #[]
  return acc.2
where
  go (e : Expr) : StateT (Array Name) MetaM Unit := do
    match e with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => return
    | .mdata _ b => go b
    | _ => pure ()
    if ← (Meta.isProof e <||> Meta.isType e) then return
    match e with
    | .const n _ => modify (·.push n)
    | .app .. => e.withApp fun f args => do go f; for a in args do go a
    | .lam .. => Meta.lambdaTelescope e fun _ b => go b
    | .letE n t v b _ => do
      go v
      Meta.withLetDecl n t v fun x => go (b.instantiate1 x)
    | .proj _ _ s => go s
    | _ => return

/-- The walk: every reached constant, and the flagged ones with their flag. -/
def walk (roots : List Name) :
    MetaM (Except String (Std.HashSet Name × Array (Name × String))) := do
  -- `via n`: the constant that first reached `n`, to name the path
  let mut via : Std.HashMap Name Name := {}
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut flagged : Array (Name × String) := #[]
  let mut todo : Array Name := roots.toArray
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | return .error s!"{n}: not a constant"
    if let some (f, instead) := flagOf env n then
      let mut path := #[]
      let mut p := n
      while let some q := via[p]? do
        path := path.push q
        p := q
      let f := if path.isEmpty then f else s!"{f} (via {" ← ".intercalate (path.map toString).toList})"
      flagged := flagged.push (n, f)
      -- the compiled code runs the replacement: walk it, not `n`'s value
      if let some r := instead then
        unless seen.contains r do
          todo := todo.push r
          unless via.contains r do via := via.insert r n
      continue
    -- as the code generator (`Lean.Compiler.LCNF.getDeclInfo?`): a `partial`
    -- definition compiles from its unsafe recursive version, whose value is
    -- the definition's body, not the opaque inhabitant the kernel holds
    let ci := (env.find? (Compiler.mkUnsafeRecName n)).getD ci
    let value? : Option Expr := match ci with
      | .defnInfo v => some v.value
      | .opaqueInfo v => some v.value
      | _ => none
    if ci matches .axiomInfo _ then
      let mut path := #[]
      let mut p := n
      while let some q := via[p]? do
        path := path.push q
        p := q
      flagged := flagged.push (n, s!"an axiom: no definition to run (via {" ← ".intercalate (path.map toString).toList})")
      continue
    let some v := value? | continue
    for c in ← callees v do
      unless seen.contains c do
        todo := todo.push c
        unless via.contains c do via := via.insert c n
  return .ok (seen, flagged)

/-- The allowlist on the one line of `text` holding the marker: the text
from the marker to the next `}` is groups separated by `; `, each a label
(free text without `: `), then `: `, then its names, each in backticks,
separated by `, `. -/
def allowFromText (text : String) : Except String (List Name) := do
  let marker := "compiled-chain allowlist, exactly {"
  let lines := (text.splitOn "\n").filter (fun l => (l.splitOn marker).length > 1)
  unless lines.length == 1 do
    throw s!"{lines.length} lines hold the marker `{marker}`, not 1"
  let l := lines.head!
  let parts := l.splitOn marker
  unless parts.length == 2 do throw s!"the marker `{marker}` occurs {parts.length - 1} times"
  let body := (parts[1]!.splitOn "}").head!
  let mut out := #[]
  for g in body.splitOn "; " do
    let gs := g.splitOn ": "
    unless gs.length == 2 do
      throw s!"allowlist group `{g}` is not one label, `: ` and its names"
    for it in gs[1]!.splitOn ", " do
      let it := it.trimAscii.toString
      unless it.length ≥ 3 && it.startsWith "`" && it.endsWith "`" do
        throw s!"allowlist entry `{it}` is not one name in backticks"
      let s := (it.drop 1).dropEnd 1
      if s.toString.any (· == '`') then throw s!"allowlist entry `{it}` is not one name in backticks"
      let n := s.toString.toName
      unless !n.isAnonymous && n.toString == s.toString do
        throw s!"allowlist entry `{it}` is not one name in backticks"
      out := out.push n
  return out.toList

def run (roots : List Name) (allow : List Name) (src : String) : CommandElabM Unit := do
  let env ← getEnv
  -- plain strings, so that no message wraps across lines
  let rootsS := toString roots
  let mut bad : Nat := 0
  for r in roots do
    unless env.contains r do
      logError m!"compiled-chain: the root {r} is not a constant"
      bad := bad + 1
  if roots.isEmpty then
    logError m!"compiled-chain: no roots"
    bad := bad + 1
  let allowSet := Std.HashSet.ofList allow
  if allowSet.size != allow.length then
    logError m!"compiled-chain: the allowlist ({src}) names a constant twice"
    bad := bad + 1
  match ← liftTermElabM (walk roots) with
  | .error e => logError m!"compiled-chain: {e}"
  | .ok (seen, flagged) =>
    for (n, f) in flagged do
      unless allowSet.contains n do
        logError m!"compiled-chain: {n}: {f}, reached from {rootsS} and not on the allowlist ({src})"
        bad := bad + 1
    for a in allow do
      unless flagged.any (·.1 == a) do
        logError m!"compiled-chain: {a}: on the allowlist ({src}) but not a flagged constant of the chain"
        bad := bad + 1
    let names := ((flagged.map (·.1.toString)).qsort (· < ·)).toList
    logInfo m!"compiled-chain: {seen.size} constants reached from {rootsS}, {flagged.size} flagged ({", ".intercalate names}), {bad} failures"

syntax (name := checkChainFrom) "#check_compiled_chain " ident+ " allow_from " str : command
syntax (name := checkChainList) "#check_compiled_chain " ident+ " allow " ident* : command

@[command_elab checkChainFrom] def elabFrom : CommandElab := fun stx => do
  let roots := stx[1].getArgs.toList.map (·.getId)
  let path := stx[3].isStrLit?.getD ""
  let text ← try IO.FS.readFile path catch _ =>
    throwError m!"compiled-chain: cannot read {path}"
  match allowFromText text with
  | .error e => logError m!"compiled-chain: {path}: {e}"
  | .ok names => run roots names path

@[command_elab checkChainList] def elabList : CommandElab := fun stx => do
  let roots := stx[1].getArgs.toList.map (·.getId)
  let names := stx[3].getArgs.toList.map (·.getId)
  run roots names "inline"

end ChainCheck
