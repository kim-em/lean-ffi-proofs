/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontendEmbed

/-!
# Reading a frozen unit

Queries on what `include_c` gives (`LeanCFrontend.Embed.Included`), for the
tests that the frozen ASTs hold the expected definitions and prototypes.
The literals are `noncomputable` (as the frontend's documentation
advises: compiling one takes three times as long and an `.olean` fourteen
times as large), and the tests are theorems about them, decided by kernel
reduction (`decide +kernel`; the frontend's docs/INTERFACE.md, *Proofs by
reduction*). So the queries are written for the kernel: they walk the
literal's arrays as lists (`Array.toList` of the literal's `Array.mk` is
its list; the kernel reduces `Array`'s own loops far more slowly), and
compare types and the declarations' parts, never whole functions or
expressions, whose derived `BEq` is `partial` and does not reduce.
-/

namespace LeanFFIC.Frozen

open LeanCFrontend

/-- `uint64_t` on the target: `unsigned long`, written through the
typedef name. -/
def uint64T : Ast.QualType := .mk (.int .ulong) {} (some "uint64_t")

/-- The prototype `uint64_t (uint64_t, ..., uint64_t)` with `n`
parameters, not variadic. -/
def uint64Fn (n : Nat) : Ast.FunType := .mk uint64T (List.replicate n uint64T) false true

/-- The function of the unit named `name`, if it declares one. -/
def function? (u : Embed.Included) (name : String) : Option Ast.FunctionDecl :=
  u.elaborated.program.functions.toList.find? (·.name == name)

/-- The unit defines `name` with external linkage, under the symbol
`name`, with the prototype `ty` and a body. -/
def definesExternal (u : Embed.Included) (name : String) (ty : Ast.FunType) : Bool :=
  match function? u name with
  | some f => f.symbol == name && f.type == ty && f.linkage == .external &&
      f.definition == .external && f.body.isSome
  | none => false

/-- The unit declares `name` with external linkage, under the symbol
`name`, with the prototype `ty` (its `prototyped` bit included) and no
definition. -/
def declaresOnly (u : Embed.Included) (name : String) (ty : Ast.FunType) : Bool :=
  match function? u name with
  | some f => f.symbol == name && f.type == ty && f.linkage == .external && f.definition == .none && f.body.isNone
  | none => false

/-- The type the typedef name `name` denotes in the unit, if it has one at
file scope. -/
def typedef? (u : Embed.Included) (name : String) : Option Ast.QualType :=
  u.elaborated.program.typedefs.toList.findSome? fun (n, t) => if n == name then some t else none

/-- The unit defines `name` as an inline function with internal linkage
(`static inline`, as `lean.h` defines its accessors), with a body. -/
def definesStaticInline (u : Embed.Included) (name : String) : Bool :=
  match function? u name with
  | some f => f.isInline && f.linkage == .internal && f.definition == .internal && f.body.isSome
  | none => false

/-- The symbols the unit defines with external linkage, by name: its
functions with an external definition, then its objects with external
linkage that are defined, tentative definitions included. -/
def externalDefinitions (u : Embed.Included) : List String :=
  (u.elaborated.program.functions.toList.filter (·.definition == .external)).map (·.name) ++
  (u.elaborated.program.globals.toList.filter fun g =>
    g.linkage == .external && g.status != .declaration).map (·.name)

/-- The SHA-256 the unit's record gives for the file at the logical path
`path`, if the elaboration read it. -/
def readHash? (u : Embed.Included) (path : String) : Option String :=
  u.record.events.toList.findSome? fun
    | .read p h => if p == path then h else none
    | _ => none

/-- The unit's elaboration gave no diagnostic, warnings included. -/
def quiet (u : Embed.Included) : Bool := u.elaborated.diagnostics.isEmpty

end LeanFFIC.Frozen
