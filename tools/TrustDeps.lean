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
`C name file line kind owner`: the file and line of the declaration that
owns it, the line of its name (a constructor, a projection, a recursor or an
auxiliary definition such as a matcher or `_unary` is owned by its
inductive, structure or definition), its kind, and the owner's name. For every definition,
opaque, inductive and constructor among them, a line `R name used` for each
package constant its type, value or constructors' types use outside a
proof (a subterm whose type is a proposition is skipped, so a theorem a
definition's proof uses, and whatever that proof mentions, are not uses),
and, but for a `Decidable` instance, for each other member of its mutual
block: a block compiled to one
shared definition (`_mutual`) is owned by its first member, but what each
member means rests on the others.

A definition whose type, after its binders, is `Decidable p` (an instance of
`Decidable`, `DecidableEq`, `DecidablePred` or `DecidableRel`, derived ones
included) has the kind `decidable`, and only its type is walked: `Decidable p`
is a subsingleton, so which instance a `decide`, an `if` or a derived `==`
uses does not change what it means, but `p` does, and its constants are uses.
An instance of a Prop-valued class (a theorem to Lean) has the kind
`propinst`, and its type is walked like a definition's. A matcher
(`f.match_1`) has the kind `matcher`: Lean may reuse one made for
an earlier definition `f`, so a definition that uses it need not use `f`;
the check follows what the matcher uses instead.

Every namespace's scoped declarations are activated first, so that a
`scoped instance` is recognized as an instance; a `local instance` is in no
imported table, so it has no `I` line (a trusted anonymous one is then
matched to no declaration, and the check fails), and a Prop-valued one is
told by its type's class instead: so is any theorem whose type is a class,
which the check takes as a root only when it is an instance. For every instance, a line
`I name class type`: its class and the head of
its class's first explicit argument (`-` if that is not a constant), which
name a derived instance (`deriving instance C for T`) the source does not.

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
    -- a projection to a parent whose fields are copied in (not a subobject)
    if (env.getAuxParentProjectionInfo? n).isSome then return ← owner n.getPrefix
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
  | .proj s _ b =>
    if pkg s then modify (·.insert s)
    uses pkg b
  | _ => pure ()

/-- Whether `t`, after its binders, is `Decidable p`. -/
def isDecidableType (t : Expr) : MetaM Bool :=
  try
    forallTelescopeReducing t fun _ b => do
      return (← whnf b).isAppOfArity ``Decidable 1
  catch _ => pure false

/-- The index of the first explicit binder of `t`. -/
def firstExplicit : Expr → Nat → Option Nat
  | .forallE _ _ b bi, i => if bi.isExplicit then some i else firstExplicit b (i + 1)
  | _, _ => none

/-- An instance's class, as its type states it (`DecidableEq T`, not
the `Decidable (a = b)` it unfolds to), and the head of its class's first
explicit argument. -/
def instanceHead (t : Expr) : MetaM (Name × Name) :=
  try
    forallTelescope t fun _ b => do
      let some c := b.getAppFn.constName? | return (.anonymous, .anonymous)
      let args := b.getAppArgs
      let some info := (← getEnv).find? c | return (c, .anonymous)
      let hd := match firstExplicit info.type 0 with
        | some i => (args[i]?.bind (·.getAppFn.constName?)).getD .anonymous
        | none => .anonymous
      return (c, hd)
  catch _ => pure (.anonymous, .anonymous)

def run (also : List String) : MetaM Unit := do
  -- a `scoped instance` is in the instance table only while its namespace
  -- is open: open them all, so that every instance is recognized
  for ns in (← getEnv).getNamespaces.toList do
    activateScoped ns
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
    -- an instance of a Prop-valued class is a theorem, whose stated type is still checked;
    -- told by its type's class, so that a `local instance` (in no imported table) counts too
    let propInst ← match ci with
      | .thmInfo d => do
        if isInstanceCore env n then pure true else
        try forallTelescope d.type fun _ b =>
            pure (b.getAppFn.constName?.any (isClass env))
        catch _ => pure false
      | _ => pure false
    let kind := if dec then "decidable" else if isMatcherCore env n then "matcher"
      else if propInst then "propinst" else kindOf ci
    IO.println s!"C\t{n}\t{file}\t{line}\t{kind}\t{o}"
    if isInstanceCore env n then
      let (c, hd) ← instanceHead ci.type
      IO.println s!"I\t{n}\t{c}\t{if hd.isAnonymous then "-" else toString hd}"
    let exprs : List Expr ← match ci with
      | .defnInfo d => pure (if dec then [d.type] else [d.type, d.value])
      | .opaqueInfo d => pure [d.type, d.value]
      | .inductInfo d => pure [d.type]
      | .ctorInfo d => pure [d.type]
      | .thmInfo d => pure (if propInst then [d.type] else [])
      | _ => pure []
    let mut used : NameSet := {}
    for e in exprs do
      let ((), s) ← (uses pkg e).run used
      used := s
    let block : List Name := match ci with
      | .defnInfo d => d.all
      | .opaqueInfo d => d.all
      | .inductInfo d => d.all
      | _ => []
    -- a Decidable instance's uses are its type's alone
    for m in (if dec then [] else block) do
      if m != n && pkg m then used := used.insert m
    for u in used.toList.toArray.qsort Name.lt do
      if u != n then IO.println s!"R\t{n}\t{u}"

/-- `unsafe` for `enableInitializersExecution`, which runs the imported modules' initializers. -/
unsafe def main (args : List String) : IO UInt32 := do
  -- `--also M` counts the module `M` (at `probe/M.lean`) as the package's: the self-test's probe
  let (also, rest) := match args with
    | "--also" :: m :: rest => ([m], rest)
    | rest => ([], rest)
  if rest.isEmpty then IO.eprintln "usage: TrustDeps [--also Module] Module..."; return 2
  let mods := rest.toArray.map String.toName
  initSearchPath (← findSysroot)
  -- the matcher and instance tables are environment extensions, filled only when loaded
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<TrustDeps>", fileMap := default, maxHeartbeats := 0 }
  match ← ((run also).run' {} |>.run' ctx { env }).toBaseIO with
  | .ok () => return 0
  | .error e => IO.eprintln s!"TrustDeps: {← e.toMessageData.toString}"; return 1
