/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
# The compiled-chain check

`#check_compiled_chain r₁ r₂ ... allow_from "FILE"` (or `allow n₁ n₂ ...`)
walks the transitive closure of the constants the roots `rᵢ` reach,
mirroring the code generator where it departs from the kernel's values:
- the constants in each reached definition's (or `opaque`'s) value, except
  inside its proofs and type formers, which compilation erases;
- for a definition with an unsafe recursive version (`partial`, or
  recursive), that version's value, as `Lean.Compiler.LCNF.getDeclInfo?`
  compiles it, not the value the kernel holds;
- for an `@[implemented_by]` constant, its replacement, not its value;
  for a `@[csimp]` constant, both its replacement and its own body (a
  call site compiled before the theorem calls the body); `@[csimp]` is
  checked first, as the code generator rewrites call sites first;
- for a match on (a recursor of), a projection of or a constructor of a
  type with a builtin representation, the calls its lowering adds
  (`lowering`).
Inductive types, other recursors and constructors, and quotients are
leaves. Each reached constant whose compiled code is not its Lean
definition is *flagged*: it carries `@[extern]` or `@[implemented_by]`, a
`@[csimp]` theorem replaces it, or it is an axiom. The `@[implemented_by]`
Lean generates on an inductive's `ctorIdx` is not flagged; its replacement
is walked.

The check fails unless the flagged set is exactly the allowlist: every
flagged constant listed, every listed constant flagged. It also fails on a
flagging attribute or `@[csimp]` theorem declared outside the import
closure of the roots' modules, which their compilation did not see (with
a root in the running file, every module counts). With `allow_from`, the
allowlist is read from `FILE` (docs/TRUST.md): the one line holding the
marker `compiled-chain allowlist, exactly {`, and between it and the next
`}` groups separated by `; `, each a label, `: ` and its names, each in
backticks, separated by `, `; the run reports each group's size. Each
violation is an error, so the module running the command fails to build.
The summary names the roots, how many constants were reached and which
were flagged.
-/

open Lean Elab Command

namespace ChainCheck

/-- Whether `impl` is the replacement Lean generates for an inductive's
`ctorIdx`: exactly `T.ctorIdx._impl` for `T.ctorIdx`, `T` an inductive. -/
def isGeneratedCtorIdx (env : Environment) (n impl : Name) : Bool :=
  match n with
  | .str t "ctorIdx" => impl == n.str "_impl" && (env.find? t matches some (.inductInfo _))
  | _ => false

/-- What a constant's compiled code runs instead of its Lean definition, if
anything: the kind (for the messages), the attribute or theorem that says
so, and the definition it runs, if Lean has one (an `@[implemented_by]`
replacement or a `@[csimp]` target). In the code generator's order: a
`@[csimp]` rewrites the call site first. -/
def flagOf (env : Environment) (n : Name) : Option (String × Option Name) :=
  if let some e := (Compiler.CSimp.ext.getState env).map.find? n then
    some (s!"@[csimp] {e.thmName} (to {e.toDeclName})", some e.toDeclName)
  else if (externAttr.getParam? env n).isSome then some ("@[extern]", none)
  else if let some impl := Compiler.implementedByAttr.getParam? env n then
    some (s!"@[implemented_by {impl}]", some impl)
  else none

/-- The calls the code generator adds when it lowers a match on, a
projection of or a constructor of a type with a builtin representation
(`Lean.Compiler.LCNF.ToMono` at the pinned toolchain: `casesNatToMono`,
`casesIntToMono`, `casesUIntToMono`, `casesArrayToMono`,
`casesByteArrayToMono`, `casesFloatArrayToMono`, `casesStringToMono`,
`casesFloatToMono`, `casesFloat32ToMono`, `casesThunkToMono`,
`casesTaskToMono`, and `Nat.succ` as `Nat.add`). Over-approximated: any
match, projection or constructor of the type adds all of them. -/
def lowering (t : Name) : Array Name :=
  if t == ``Nat then #[``Nat.decEq, ``Nat.sub, ``Nat.add]
  else if t == ``Int then #[``Int.ofNat, ``Int.decLt, ``Int.natAbs, ``Nat.sub]
  else if t == ``UInt8 || t == ``UInt16 || t == ``UInt32 || t == ``UInt64 || t == ``USize then
    #[.str t "toBitVec"]
  else if t == ``Array then #[``Array.toList]
  else if t == ``ByteArray then #[``ByteArray.data]
  else if t == ``FloatArray then #[``FloatArray.data]
  else if t == ``String then #[``String.toByteArray]
  else if t == ``Float then #[``Float.toModel]
  else if t == ``Float32 then #[``Float32.toModel]
  else if t == ``Thunk then #[``Thunk.get]
  else if t == ``Task then #[``Task.get]
  else #[]

/-- The constants a value's compiled code may call: the constants in it,
except inside its proofs and type formers, which compilation erases, and
the lowering's calls for each projection in it. -/
partial def callees (e : Expr) : MetaM (Array Name) := do
  let acc ← go e |>.run #[]
  return acc.2
where
  go (e : Expr) : StateT (Array Name) MetaM Unit := do
    match e with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => return
    | .mdata _ b => go b
    | _ => pure ()
    if ← (Meta.isProof e <||> Meta.isTypeFormer e) then return
    match e with
    | .const n _ => modify (·.push n)
    | .app .. => e.withApp fun f args => do go f; for a in args do go a
    | .lam .. => Meta.lambdaTelescope e fun _ b => go b
    | .letE n t v b _ => do
      go v
      Meta.withLetDecl n t v fun x => go (b.instantiate1 x)
    | .proj t _ s => do
      modify (· ++ lowering t)
      go s
    | _ => return

/-- The modules `mods` import, transitively, and themselves. -/
def importClosure (env : Environment) (mods : Array Name) : Std.HashSet Name := Id.run do
  let names := env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for h : i in [:names.size] do
    idx := idx.insert names[i] i
  let mut seen : Std.HashSet Name := {}
  let mut todo := mods
  while todo.size > 0 do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := idx[m]? then
      if let some d := env.header.moduleData[i]? then
        for imp in d.imports do
          todo := todo.push imp.module
  return seen

/-- The module whose entries of the attribute `attr` set it on `n`, if an
imported one did. -/
def attrModule {α : Type} (env : Environment) (attr : ParametricAttribute α) (n : Name) :
    Option Name := Id.run do
  let names := env.header.moduleNames
  for h : i in [:names.size] do
    if (attr.ext.getModuleEntries env i).any (·.1 == n) then return some names[i]
  return none

/-- Where the attribute, or the `@[csimp]` theorem, that makes `n`'s compiled
code differ from its definition was declared: `none` when this file, not
an imported module, declares it. -/
def flagModule (env : Environment) (n : Name) : Option Name :=
  if let some e := (Compiler.CSimp.ext.getState env).map.find? n then
    (env.getModuleIdxFor? e.thmName).bind (env.header.moduleNames[·]?)
  else if (externAttr.getParam? env n).isSome then attrModule env externAttr n
  else attrModule env Compiler.implementedByAttr n

/-- The walk: every reached constant, the flagged ones with their flag, and
the failures it finds itself (a constant missing, or flagged by an
attribute or theorem outside the roots' modules' import closure, which
their compilation did not see). -/
def walk (roots : List Name) :
    MetaM (Std.HashSet Name × Array (Name × String) × Array String) := do
  let env ← getEnv
  -- the roots' modules, or every module when a root is this file's
  let rootMods := roots.toArray.map (fun r => (env.getModuleIdxFor? r).bind (env.header.moduleNames[·]?))
  let closure? : Option (Std.HashSet Name) :=
    if rootMods.all (·.isSome) then some (importClosure env (rootMods.filterMap id)) else none
  -- `via n`: the constant that first reached `n`, to name the path
  let mut via : Std.HashMap Name Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut flagged : Array (Name × String) := #[]
  let mut errs : Array String := #[]
  let mut todo : Array Name := roots.toArray
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let mut path := #[]
    let mut p := n
    while let some q := via[p]? do
      path := path.push q
      p := q
    let viaS := if path.isEmpty then "" else s!" (via {" ← ".intercalate (path.map toString).toList})"
    let some ci := env.find? n | do
      errs := errs.push s!"{n}: not a constant{viaS}"
      continue
    let mut next : Array Name := #[]
    -- as the code generator (`Lean.Compiler.LCNF.getDeclInfo?`): a
    -- definition with an unsafe recursive version (`partial`, or
    -- recursive) compiles from it, not from the value the kernel holds
    let body : MetaM (Array Name) := do
      match (env.find? (Compiler.mkUnsafeRecName n)).getD ci with
      | .defnInfo v => callees v.value
      | .opaqueInfo v => callees v.value
      | .recInfo _ => return lowering n.getPrefix
      | .ctorInfo v => return lowering v.induct
      | _ => return #[]
    if let some (f, instead) := flagOf env n then
      if let some impl := instead then
        if isGeneratedCtorIdx env n impl then
          -- not flagged: the generated replacement is walked instead
          next := #[impl]
        else
          flagged := flagged.push (n, f ++ viaS)
          next := #[impl]
        -- a `@[csimp]` applies at call sites compiled after its theorem; a
        -- caller compiled before it calls the constant's own body: walk both
        if (Compiler.CSimp.ext.getState env).map.contains n then
          next := next ++ (← body)
      else
        flagged := flagged.push (n, f ++ viaS)
      if let some cl := closure? then
        match flagModule env n with
        | some m =>
          unless cl.contains m do
            errs := errs.push s!"{n}: {f} is declared in {m}, outside the roots' import closure{viaS}"
        | none => errs := errs.push s!"{n}: {f} is not declared in an imported module{viaS}"
    else if ci matches .axiomInfo _ then
      flagged := flagged.push (n, s!"an axiom: no definition to run{viaS}")
    else
      next ← body
    for c in next do
      unless seen.contains c do
        todo := todo.push c
        unless via.contains c do via := via.insert c n
  return (seen, flagged, errs)

/-- The allowlist on the one line of `text` holding the marker: the text
from the marker to the next `}` is groups separated by `; `, each a label
(free text without `: `), then `: `, then its names, each in backticks,
separated by `, `. -/
def allowFromText (text : String) : Except String (List Name × List Nat) := do
  let marker := "compiled-chain allowlist, exactly {"
  let lines := (text.splitOn "\n").filter (fun l => (l.splitOn marker).length > 1)
  unless lines.length == 1 do
    throw s!"{lines.length} lines hold the marker `{marker}`, not 1"
  let l := lines.head!
  let parts := l.splitOn marker
  unless parts.length == 2 do throw s!"the marker `{marker}` occurs {parts.length - 1} times"
  let rest := parts[1]!.splitOn "}"
  unless rest.length ≥ 2 do throw "no closing brace ends the allowlist"
  let body := rest.head!
  let mut out := #[]
  let mut sizes := #[]
  for g in body.splitOn "; " do
    let gs := g.splitOn ": "
    unless gs.length == 2 do
      throw s!"allowlist group `{g}` is not one label, `: ` and its names"
    let items := gs[1]!.splitOn ", "
    sizes := sizes.push items.length
    for it in items do
      let it := it.trimAscii.toString
      unless it.length ≥ 3 && it.startsWith "`" && it.endsWith "`" do
        throw s!"allowlist entry `{it}` is not one name in backticks"
      let s := (it.drop 1).dropEnd 1
      if s.toString.any (· == '`') then throw s!"allowlist entry `{it}` is not one name in backticks"
      let n := s.toString.toName
      unless !n.isAnonymous && n.toString == s.toString do
        throw s!"allowlist entry `{it}` is not one name in backticks"
      out := out.push n
  return (out.toList, sizes.toList)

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
  let (seen, flagged, errs) ← liftTermElabM (walk roots)
  for e in errs do
    logError m!"compiled-chain: {e}, reached from {rootsS}"
    bad := bad + 1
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
  | .ok (names, sizes) =>
    logInfo m!"compiled-chain: {path}'s allowlist groups have {", ".intercalate (sizes.map toString)} names"
    run roots names path

@[command_elab checkChainList] def elabList : CommandElab := fun stx => do
  let roots := stx[1].getArgs.toList.map (·.getId)
  let names := stx[3].getArgs.toList.map (·.getId)
  run roots names "inline"

end ChainCheck
