/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
Prints what each definition of the package uses, for
`scripts/trust-coverage.py --deps`: the definitions a trusted definition's
meaning rests on must be trusted too.

For every constant the given modules' package modules declare (those under
`LeanObjectModel` and `LeanObjectModelVerif`, internal ones included), a line
`C name file line kind`: the file and line of the declaration that owns it,
the line of its name (a constructor, a projection, a recursor or an
auxiliary definition such as a matcher or `_unary` is owned by its
inductive, structure or definition), and its kind. For every definition,
opaque, inductive and constructor among them, a line `R name used` for each
package constant its type, value or constructors' types use outside a
proof: a subterm whose type is a proposition is skipped, so a theorem a
definition's proof uses, and whatever that proof mentions, are not uses.

A definition whose type, after its binders, is `Decidable p` (an instance of
`Decidable`, `DecidableEq`, `DecidablePred` or `DecidableRel`, derived ones
included) has the kind `decidable`, and only its type is walked: `Decidable p`
is a subsingleton, so which instance a `decide`, an `if` or a derived `==`
uses does not change what it means, but `p` does, and its constants are uses.

Usage: `lake env lean --run tools/TrustDeps.lean [--also Probe] Module... > deps.txt`
-/

open Lean Meta

/-- A module of the package, and its source file. -/
def packageFile? (also : List String) (m : Name) : Option String :=
  let s := m.toString
  if s == "LeanObjectModel" || s.startsWith "LeanObjectModel." then
    some (s.replace "." "/" ++ ".lean")
  else if s.startsWith "LeanObjectModelVerif." then
    some ("verif/" ++ s.replace "." "/" ++ ".lean")
  else if also.contains s then some ("probe/" ++ s ++ ".lean")
  else none

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-- The declaration that owns `n`: a constructor's inductive, a projection's
structure, an auxiliary recursor's or an internal constant's (one with no
declaration range of its own) nearest named prefix. -/
partial def owner (n : Name) : MetaM Name := do
  let env ← getEnv
  match env.find? n with
  | some (.ctorInfo c) => return c.induct
  | some (.recInfo _) => owner n.getPrefix
  | _ =>
    if let some s := env.getProjectionStructureName? n then return s
    if isAuxRecursor env n || isNoConfusion env n then return ← owner n.getPrefix
    if (← findDeclarationRangesCore? n).isSome then return n
    if n.isAnonymous then return n
    owner n.getPrefix

/-- The package constants `e` uses outside its proofs. -/
partial def uses (pkg : Name → Bool) (e : Expr) : StateRefT NameSet MetaM Unit := do
  if !(e.getUsedConstants.any pkg) then return
  if ← (try isProof e catch _ => pure false) then return
  match e with
  | .const n _ => modify (·.insert n)
  | .app f a => uses pkg f; uses pkg a
  | .lam n t b bi | .forallE n t b bi =>
    uses pkg t
    withLocalDecl n bi t fun x => uses pkg (b.instantiate1 x)
  | .letE n t v b _ =>
    uses pkg t; uses pkg v
    withLetDecl n t v fun x => uses pkg (b.instantiate1 x)
  | .mdata _ b => uses pkg b
  | .proj _ _ b => uses pkg b
  | _ => pure ()

/-- Whether `t`, after its binders, is `Decidable p`. -/
def isDecidableType (t : Expr) : MetaM Bool :=
  try
    forallTelescopeReducing t fun _ b => do
      return (← whnf b).isAppOfArity ``Decidable 1
  catch _ => pure false

def run (also : List String) : MetaM Unit := do
  let env ← getEnv
  let fileOf (n : Name) : Option String := do
    let idx ← env.getModuleIdxFor? n
    packageFile? also env.header.moduleNames[idx.toNat]!
  let pkg (n : Name) : Bool := (fileOf n).isSome
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if pkg n then names := names.push n
  for n in names.qsort Name.lt do
    let some ci := env.find? n | continue
    let o ← owner n
    let line ← match ← findDeclarationRangesCore? o with
      | some r => pure (toString r.selectionRange.pos.line)
      | none => pure "0"
    let file := (fileOf o).getD ((fileOf n).getD "?")
    let dec ← match ci with
      | .defnInfo d => isDecidableType d.type
      | _ => pure false
    IO.println s!"C\t{n}\t{file}\t{line}\t{if dec then "decidable" else kindOf ci}"
    let exprs : List Expr ← match ci with
      | .defnInfo d => pure (if dec then [d.type] else [d.type, d.value])
      | .opaqueInfo d => pure [d.type, d.value]
      | .inductInfo d => pure [d.type]
      | .ctorInfo d => pure [d.type]
      | _ => pure []
    let mut used : NameSet := {}
    for e in exprs do
      let ((), s) ← (uses pkg e).run used
      used := s
    for u in used.toList.toArray.qsort Name.lt do
      if u != n then IO.println s!"R\t{n}\t{u}"

def main (args : List String) : IO UInt32 := do
  -- `--also M` counts the module `M` (at `probe/M.lean`) as the package's: the self-test's probe
  let (also, rest) := match args with
    | "--also" :: m :: rest => ([m], rest)
    | rest => ([], rest)
  if rest.isEmpty then IO.eprintln "usage: TrustDeps [--also Module] Module..."; return 2
  let mods := rest.toArray.map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }) {}
  let ctx : Core.Context := { fileName := "<TrustDeps>", fileMap := default, maxHeartbeats := 0 }
  match ← ((run also).run' {} |>.run' ctx { env }).toBaseIO with
  | .ok () => return 0
  | .error e => IO.eprintln s!"TrustDeps: {← e.toMessageData.toString}"; return 1
