/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.Derive
public import Lean.Elab.Deriving.Basic
public import Lean.Elab.Deriving.Util
public import Lean.Compiler.LCNF.ToImpureType
public import Lean.Compiler.LCNF.Types
public import Lean.Compiler.LCNF.Util

/-!
# `deriving LeanRepr`

A derive handler for `LeanObjectModel.LeanRepr` (PLAN.md, *The package*, decision
Q-I a). It reads the layout the compiler persisted for each constructor
(`Lean.Compiler.LCNF.getCtorLayout`, the `ctorLayoutExt` that `EmitC`
emits from), and the type's IR representation (`nameToImpureType`,
`hasTrivialImpureStructure?`), and writes the representation as plain
definitions in the user's module, with the layout's numbers as literals:

- `T.leanBoxed H x w`: for a constructor with no object fields and an
  empty scalar area, `w = box cidx`; otherwise a `CtorObjAt` with the
  constructor's tag, object-field count and scalar-area size
  (`8 * usize + ssize`), each object field at its index represented by its
  type's `LeanRepr.boxed`, each `usize` field and scalar field at its
  offset by its type's `LeanRepr.repr` of the stored bytes;
- `T.leanDom x`: every relevant field is in its type's domain; the
  instance's domain adds `Representable`, as `LeanRepr.ofBoxedR` does;
- `T.leanDecBoxed`: the decision procedure, for `LeanReprDec`.

Enumerations (every constructor without relevant fields, at least two
of them) are passed as `uint8_t`, `uint16_t` or `uint32_t`, as the
compiler chooses by constructor count, and boxed as `lean_box(cidx)`. A
type with one constructor and no relevant fields is `lean_box(0)`. A
trivial structure (one constructor, one relevant field) is represented as
its field.

Rejected, with an error: indexed families, mutual and nested inductives,
types outside `Type`, types without constructors, types or constructors
that are private, spilled object fields (more than
`LEAN_MAX_CTOR_NUM_OBJS`), `void` fields, and single-field structures
whose field type is not, as written, a builtin scalar type or an applied
inductive type (whose own single field, if it is a wrapper too, passes
the same test): definitions (even aliases), casts and transports, and
bare parameters, whose ABI the compiler can choose differently in
different contexts. An accepted wrapper is represented as its field. Directly recursive types
are supported, also through reducible aliases (the generated definitions recurse structurally). Instances
`[LeanRepr α]` are required only for the parameters some relevant field
mentions.

Use: in a non-module file, `import LeanObjectModelDerive`; in a module, `public
import LeanObjectModel` and `meta import LeanObjectModelDerive` (the handler runs at
compile time only). Then `deriving LeanRepr` (or `deriving instance
LeanObjectModel.LeanRepr for T`) adds `LeanRepr` and `LeanReprDec` instances.

This handler is not trusted (`docs/TRUST.md`): the definitions it
generates are the trusted statements, and they sit in the user's module.
The user's declaration and axiom checks see them there, but cannot tell
whether a layout matches what Lean emits; the fixtures check that for
the test types only, so another type's generated layout needs an
independent review, or the handler is trusted for it (`docs/TRUST.md`).
-/

open Lean Elab Command Term Meta
open Lean.Compiler.LCNF (getCtorLayout nameToImpureType hasTrivialImpureStructure? CtorFieldInfo)
open Lean.Compiler.LCNF.ImpureType renaming uint8 → irU8, uint16 → irU16, uint32 → irU32,
  uint64 → irU64, float32 → irF32, float → irF64, tagged → irTagged, object → irObject,
  tobject → irTObject
open Lean.Elab.Deriving (mkInductArgNames mkInductiveApp mkImplicitBinders)

namespace LeanObjectModel.Derive

/-- The `ScalarKind` of a layout's scalar field type. -/
def scalarKind (ty : Expr) : TermElabM (TSyntax `term) := do
  if ty == irU8 then `(LeanObjectModel.ScalarKind.u8)
  else if ty == irU16 then `(LeanObjectModel.ScalarKind.u16)
  else if ty == irU32 then `(LeanObjectModel.ScalarKind.u32)
  else if ty == irU64 then `(LeanObjectModel.ScalarKind.u64)
  else if ty == irF32 then `(LeanObjectModel.ScalarKind.f32)
  else if ty == irF64 then `(LeanObjectModel.ScalarKind.f64)
  else throwError "deriving LeanRepr: unexpected scalar field type {ty}"

/-- `a ∧ b ∧ ... ∧ True`-free conjunction; `True` if empty. -/
def mkAnd (ts : Array (TSyntax `term)) : TermElabM (TSyntax `term) := do
  match ts.back? with
  | none => `(True)
  | some last => ts.pop.foldrM (fun t acc => `($t ∧ $acc)) last

/-- Instance binders `[LeanRepr α]` (and `[LeanReprDec α]` with `dec`) for
the parameters in `Type` that `used` marks: those a relevant field's type
mentions, so a phantom parameter needs no instance. -/
def instBinders (indVal : InductiveVal) (argNames : Array Name) (used : Array Bool) (dec : Bool) :
    TermElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) :=
  forallBoundedTelescope indVal.type indVal.numParams fun xs _ => do
    let mut bs := #[]
    for i in [0:xs.size] do
      let ty ← whnf (← inferType xs[i]!)
      if ty == .sort 1 && used.getD i false then
        let a := mkIdent argNames[i]!
        bs := bs.push (← `(bracketedBinder| [LeanObjectModel.LeanRepr $a]))
        if dec then bs := bs.push (← `(bracketedBinder| [LeanObjectModel.LeanReprDec $a]))
    return bs

/-- What a constructor's field is, for the generated definitions. -/
inductive Field where
  | erased
  /-- An object field at index `i`; `recursive` if its type is the type being derived. -/
  | object (i : Nat) (recursive : Bool)
  /-- A `usize` or scalar field of kind `k` at byte offset `off` of the scalar area. -/
  | scalar (k : TSyntax `term) (off : Nat)
  deriving Inhabited

/-- A constructor: its name, index, layout sizes and fields. -/
structure Ctor where
  name : Name
  cidx : Nat
  size : Nat
  scSize : Nat
  fields : Array Field
  /-- For each field, the parameters its type mentions. -/
  params : Array (Array Nat)
  deriving Inhabited

/-- The constructors of `indVal`, from the compiler's layouts. -/
def ctors (indVal : InductiveVal) : TermElabM (Array Ctor) := do
  let T := indVal.name
  indVal.ctors.toArray.mapM fun c => do
    if isPrivateName c then
      throwError "deriving LeanRepr: `{c}` is private"
    let cinfo ← getConstInfoCtor c
    let layout ← getCtorLayout c
    let info := layout.ctorInfo
    -- Each field's type, normalized (reducible definitions such as
    -- `abbrev`s unfolded) to tell whether it is `T` itself, and the
    -- parameters it mentions.
    let types ← forallTelescopeReducing cinfo.type fun xs _ =>
      (xs.extract cinfo.numParams xs.size).mapM fun x => do
        let ty ← instantiateMVars (← whnfR (← inferType x))
        let ps := (List.range cinfo.numParams).toArray.filter fun j => ty.containsFVar xs[j]!.fvarId!
        return (ty, ps)
    if types.size != layout.fieldInfo.size then
      throwError "deriving LeanRepr: the layout of `{c}` has {layout.fieldInfo.size} fields, not {types.size}"
    let mut fields := #[]
    for i in [0:types.size] do
      let ty := types[i]!.1
      let fi := layout.fieldInfo[i]!
      let recursive := ty.getAppFn.isConstOf T
      if !recursive && (ty.find? (·.isConstOf T)).isSome then
        throwError "deriving LeanRepr: field {i + 1} of `{c}` is a nested occurrence of `{T}`, which is not supported"
      let f ← match fi with
        | .erased => pure .erased
        | .object j _ => pure (.object j recursive)
        | .usize j => pure (.scalar (← `(LeanObjectModel.ScalarKind.u64)) (8 * (j - info.size)))
        | .scalar _ off ty => pure (.scalar (← scalarKind ty) (8 * info.usize + off))
        | .void => throwError "deriving LeanRepr: field {i + 1} of `{c}` has type `void`, which is not supported"
        | .spilled .. => throwError "deriving LeanRepr: `{c}` has more than `LEAN_MAX_CTOR_NUM_OBJS` object fields; spilled fields are not supported"
      if recursive && !(f matches .object ..) then
        throwError "deriving LeanRepr: the recursive field {i + 1} of `{c}` is not an object field"
      fields := fields.push f
    return { name := c, cidx := info.cidx, size := info.size,
             scSize := 8 * info.usize + info.ssize, fields, params := types.map (·.2) }

/-- `@C _ ... _ x₁ ... xₙ`, with `_` for the parameters and erased fields. -/
def ctorPattern (indVal : InductiveVal) (c : Ctor) :
    TermElabM (TSyntax `term × Array Ident) := do
  let mut args : Array (TSyntax `term) := #[]
  for _ in [0:indVal.numParams] do args := args.push (← `(_))
  let mut vars := #[]
  for i in [0:c.fields.size] do
    let v := mkIdent (Name.mkSimple s!"x{i}")
    vars := vars.push v
    match c.fields[i]! with
    | .erased => args := args.push (← `(_))
    | _ => args := args.push v
  return (← `(@$(mkCIdent c.name) $args*), vars)

/-- The body of `T.leanBoxed` for one constructor. -/
def boxedBody (boxedFn : Ident) (c : Ctor) (vars : Array Ident) (H w : Ident) :
    TermElabM (TSyntax `term) := do
  if c.size == 0 && c.scSize == 0 then
    return ← `($w = LeanObjectModel.box $(quote c.cidx))
  let objs := mkIdent `objs
  let sc := mkIdent `sc
  let mut conj := #[]
  for i in [0:c.fields.size] do
    let x := vars[i]!
    match c.fields[i]! with
    | .erased => pure ()
    | .object j false => conj := conj.push (← `(LeanObjectModel.LeanRepr.boxed $H $x (List.getD $objs $(quote j) 0)))
    | .object j true => conj := conj.push (← `($boxedFn $H $x (List.getD $objs $(quote j) 0)))
    | .scalar k off =>
      conj := conj.push (← `(LeanObjectModel.LeanRepr.repr $H $x (LeanObjectModel.scalarField $k $sc $(quote off))))
  `(LeanObjectModel.CtorObjAt $H $w $(quote c.cidx) $(quote c.size) $(quote c.scSize)
      fun ($objs : List Nat) ($sc : List UInt8) => $(← mkAnd conj))

/-- The body of `T.leanDom` for one constructor. -/
def domBody (domFn : Ident) (c : Ctor) (vars : Array Ident) : TermElabM (TSyntax `term) := do
  let mut conj := #[]
  for i in [0:c.fields.size] do
    let x := vars[i]!
    match c.fields[i]! with
    | .erased => pure ()
    | .object _ true => conj := conj.push (← `($domFn $x))
    | _ => conj := conj.push (← `(LeanObjectModel.LeanRepr.Dom $x))
  mkAnd conj

/-- The builtin types the compiler passes as C scalars
(`builtinImpureType?`). -/
def scalarBuiltins : List Name := [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Float, ``Float32]

/-- Accepts the field type `ty` of the single-field structure `T` only if,
as written and without unfolding any definition, it is a builtin scalar
type or an inductive type applied to arguments, and, if that inductive is
itself a single-field structure, its own field type (with the arguments
substituted) passes too. Then the compiler passes the field at an ABI that
the type's head fixes: a scalar builtin's, an enumeration's, or an object;
and `T` the same. Anything else (a definition, even an alias; a cast or
transport; a bare parameter) is rejected. -/
partial def checkWrapperField (T : Name) (ty : Expr) : TermElabM Unit := do
  let reject (why : MessageData) : TermElabM Unit :=
    throwError "deriving LeanRepr: `{T}` is a single-field structure whose field type {why}, so \
      the compiler may pass it differently in different contexts; only builtin scalar types and \
      applied inductive types are accepted (unfold an alias by hand). The field type:{indentExpr ty}"
  let ty := ty.consumeMData
  match ty.getAppFn with
  | .const I _ =>
    if scalarBuiltins.contains I then return
    let some (.inductInfo _) := (← getEnv).find? I
      | reject m!"is headed by `{I}`, which is not an inductive type"
    if Lean.Compiler.LCNF.isRuntimeBuiltinType I then return
    if let some info ← hasTrivialImpureStructure? I then
      let cinfo ← getConstInfoCtor info.ctorName
      let args := ty.getAppArgs
      unless args.size == cinfo.numParams do
        reject m!"applies `{I}` to {args.size} arguments, not its {cinfo.numParams} parameters"
      let fieldTy ← forallTelescopeReducing (← instantiateForall cinfo.type args) fun xs _ => do
        let f ← inferType xs[info.fieldIdx]!
        if f.hasAnyFVar (xs.contains <| .fvar ·) then
          throwError "deriving LeanRepr: `{T}` is a single-field structure over a wrapper whose \
            field type depends on its other fields; not supported. The type:{indentExpr ty}"
        return f
      checkWrapperField T (← instantiateMVars fieldTy)
  | _ => reject "is not headed by a type constant"

/-- The commands for one inductive type. -/
def mkCmds (T : Name) : CommandElabM (Array Command) := do
  liftTermElabM do
    let indVal ← getConstInfoInduct T
    if isPrivateName T then throwError "deriving LeanRepr: `{T}` is private"
    if indVal.numIndices > 0 then
      throwError "deriving LeanRepr: `{T}` is an indexed family, which is not supported"
    if indVal.all.length > 1 then
      throwError "deriving LeanRepr: `{T}` is mutual, which is not supported"
    if indVal.isNested then
      throwError "deriving LeanRepr: `{T}` is nested, which is not supported"
    if Lean.Compiler.LCNF.isRuntimeBuiltinType T then
      throwError "deriving LeanRepr: `{T}` has a builtin runtime representation"
    let sortOk ← forallTelescopeReducing indVal.type fun _ s => return (← whnf s) == .sort 1
    unless sortOk do throwError "deriving LeanRepr: `{T}` is not in `Type`"
    if indVal.ctors.isEmpty then
      throwError "deriving LeanRepr: `{T}` has no constructors, so no values to represent"
    let argNames ← mkInductArgNames indVal
    let implicits ← mkImplicitBinders argNames
    let implicits : Array (TSyntax ``Parser.Term.bracketedBinder) := implicits.map (⟨·.raw⟩)
    let cs ← ctors indVal
    -- The parameters the relevant fields' types mention (of the trivial
    -- structure's one field, for a trivial structure).
    let triv? ← hasTrivialImpureStructure? T
    let relevant (c : Ctor) : Array (Array Nat) :=
      (c.fields.zip c.params).filterMap fun (f, ps) =>
        if f matches .erased then none else some ps
    let usedLists : Array (Array Nat) := match triv? with
      | some info => #[cs[0]!.params[info.fieldIdx]!]
      | none => cs.flatMap relevant
    let used := (List.range indVal.numParams).toArray.map fun j => usedLists.any (·.contains j)
    let reprB ← instBinders indVal argNames used false
    let decB ← instBinders indVal argNames used true
    let tApp ← mkInductiveApp indVal argNames
    let H := mkIdent `H
    let w := mkIdent `w
    let v := mkIdent `v
    let x := mkIdent `x
    let root (s : String) := mkIdent (`_root_ ++ T ++ Name.mkSimple s)
    -- A trivial structure is passed as its field, but how the compiler
    -- lowers the field's type can depend on the context (definitions
    -- unexposed under the module system, erased arguments, entry points
    -- the optimizer generates). So a wrapper is accepted only when its
    -- field's type, as written, has an ABI fixed independently of that:
    -- see `checkWrapperField`. Its representation is then the field's.
    if let some info := triv? then
      let c := cs[0]!
      let cinfo ← getConstInfoCtor c.name
      forallTelescopeReducing cinfo.type fun xs _ => do
        checkWrapperField T (← instantiateMVars (← inferType xs[cinfo.numParams + info.fieldIdx]!))
      let (pat, vars) ← ctorPattern indVal c
      let f := vars[info.fieldIdx]!
      let reprBody ← `(LeanObjectModel.LeanRepr.repr $H $f $v)
      let inst ← `(instance $(implicits ++ reprB):bracketedBinder* : LeanObjectModel.LeanRepr $tApp where
          Dom := fun $x => match $x:ident with | $pat => LeanObjectModel.LeanRepr.Dom $f
          repr := fun $H $x $v => match $x:ident with | $pat => $reprBody
          boxed := fun $H $x $w => match $x:ident with | $pat => LeanObjectModel.LeanRepr.boxed $H $f $w)
      let dec ← `(instance $(implicits ++ decB):bracketedBinder* : LeanObjectModel.LeanReprDec $tApp where
          decRepr := fun $H $x $v => match $x:ident with
            | $pat => inferInstanceAs (Decidable $reprBody)
          decBoxed := fun $H $x $w => match $x:ident with
            | $pat => inferInstanceAs (Decidable (LeanObjectModel.LeanRepr.boxed $H $f $w)))
      return #[inst, dec]
    let irType ← nameToImpureType T
    -- An enumeration, or a type with one constructor and no relevant fields.
    let enumKind? : Option (TSyntax `term × TSyntax `term) ←
      if irType == irU8 then pure (some (← `(AbiVal.u8), ← `(UInt8.ofNat)))
      else if irType == irU16 then pure (some (← `(AbiVal.u16), ← `(UInt16.ofNat)))
      else if irType == irU32 then pure (some (← `(AbiVal.u32), ← `(UInt32.ofNat)))
      else pure none
    let allNullary := cs.all fun c => c.size == 0 && c.scSize == 0
    if enumKind?.isSome || (irType == irTagged && allNullary) then
      let cidxFn := root "leanCidx"
      let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
      for c in cs do
        let (pat, _) ← ctorPattern indVal c
        let pat ← if c.fields.isEmpty then pure pat else
          let mut args : Array (TSyntax `term) := #[]
          for _ in [0:indVal.numParams + c.fields.size] do args := args.push (← `(_))
          `(@$(mkCIdent c.name) $args*)
        alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat => $(quote c.cidx)))
      let cidxDef ← `(def $cidxFn $(implicits):bracketedBinder* : $tApp → Nat $alts:matchAlt*)
      let (reprBody, ctorBox) ← match enumKind? with
        | some (abi, ofNat) => pure (← `($v = $abi ($ofNat ($cidxFn $x))), ← `(LeanObjectModel.box ($cidxFn $x)))
        | none => pure (← `($v = LeanObjectModel.AbiVal.obj (LeanObjectModel.box 0)), ← `(LeanObjectModel.box 0))
      let inst ← `(instance $(implicits ++ reprB):bracketedBinder* : LeanObjectModel.LeanRepr $tApp where
          repr := fun _ $x $v => $reprBody
          boxed := fun _ $x $w => $w = $ctorBox)
      let dec ← `(instance $(implicits ++ decB):bracketedBinder* : LeanObjectModel.LeanReprDec $tApp where
          decRepr := fun _ _ _ => inferInstanceAs (Decidable (_ = _))
          decBoxed := fun _ _ _ => inferInstanceAs (Decidable (_ = _)))
      return #[cidxDef, inst, dec]
    unless irType == irObject || irType == irTObject do
      throwError "deriving LeanRepr: unexpected IR type {irType} of `{T}`"
    -- Constructor objects.
    -- Declared under `_root_`, referred to by their full names (which also
    -- resolve to the recursive functions inside their own definitions).
    let ref (s : String) := mkIdent (T ++ Name.mkSimple s)
    let boxedFn := ref "leanBoxed"
    let domFn := ref "leanDom"
    let decFn := ref "leanDecBoxed"
    let mut boxedAlts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    let mut domAlts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    let mut decAlts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    for c in cs do
      let (pat, vars) ← ctorPattern indVal c
      let body ← boxedBody boxedFn c vars H w
      boxedAlts := boxedAlts.push (← `(Parser.Term.matchAltExpr| | $pat, $w => $body))
      domAlts := domAlts.push (← `(Parser.Term.matchAltExpr| | $pat => $(← domBody domFn c vars)))
      let mut decBody ← `(inferInstanceAs (Decidable $body))
      for i in [0:c.fields.size] do
        if c.fields[i]! matches .object _ true then
          let xi := vars[i]!
          decBody ← `(have : ∀ w, Decidable ($boxedFn $H $xi w) := $decFn $H $xi; $decBody)
      decAlts := decAlts.push (← `(Parser.Term.matchAltExpr| | $pat, $w => $decBody))
    let boxedDef ← `(def $(root "leanBoxed") $(implicits ++ reprB):bracketedBinder* ($H : LeanObjectModel.LeanHeap) :
        $tApp → Nat → Prop $boxedAlts:matchAlt*)
    let domDef ← `(def $(root "leanDom") $(implicits ++ reprB):bracketedBinder* : $tApp → Prop $domAlts:matchAlt*)
    let decDef ← `(def $(root "leanDecBoxed") $(implicits ++ decB):bracketedBinder* ($H : LeanObjectModel.LeanHeap) :
        ($x : $tApp) → ($w : Nat) → Decidable ($boxedFn $H $x $w) $decAlts:matchAlt*)
    let inst ← `(instance $(implicits ++ reprB):bracketedBinder* : LeanObjectModel.LeanRepr $tApp :=
        LeanObjectModel.LeanRepr.ofBoxedR $domFn $boxedFn)
    let dec ← `(instance $(implicits ++ decB):bracketedBinder* : LeanObjectModel.LeanReprDec $tApp :=
        ⟨LeanObjectModel.decOfBoxed ($decFn), $decFn⟩)
    return #[boxedDef, domDef, decDef, inst, dec]

/-- The handler: one set of definitions per type, exposed (in a module) so
that importers can unfold the layout statements. -/
def handler (typeNames : Array Name) : CommandElabM Bool := do
  withScope (fun sc => { sc with
      attrs := Unhygienic.run `(Parser.Term.attrInstance| expose) :: sc.attrs }) do
    for T in typeNames do
      for cmd in ← mkCmds T do
        let before := (← get).messages.toList.filter (·.severity == .error) |>.length
        elabCommand cmd
        -- Stop at the first failing definition (a field type without a
        -- `LeanRepr` instance, say) rather than repeating its error.
        if ((← get).messages.toList.filter (·.severity == .error)).length > before then
          return
  return true

initialize registerDerivingHandler ``LeanObjectModel.LeanRepr handler

end LeanObjectModel.Derive
