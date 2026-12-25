/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CtorFields
public import Lean.Elab.Deriving.Basic
public import Lean.Elab.Deriving.Util
public import Lean.Compiler.LCNF.ToImpureType
public import Lean.Compiler.LCNF.Types
public import Lean.Compiler.LCNF.Util

/-!
# `deriving LeanRepr`

A derive handler for `LeanObjectModel.LeanRepr` (PLAN.md, *The package*, and
*`deriving LeanRepr`*). It reads the layout the compiler persisted for each constructor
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
- `T.leanDecBoxed`: the decision procedure, for `LeanReprDec` (by
  instance search on a constructor's whole conjunction, up to 16
  conjuncts; beyond, decided conjunct by conjunct, so for any number of
  fields).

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
mentions (even if that field's type's own instance does not need them:
`CPyBaseResult α extends CPtr α` needs `[LeanRepr α]` though `CPtr`'s
`α` is phantom).

It also generates theorems, proved in the user's module from the generic
facts of `LeanObjectModel.CtorFields` (when each is not generated, and
what a lemma that does not elaborate does, is below), for a type with at least one
constructor stored as an object (not an enumeration, a wrapper or a
type that is `lean_box(0)`); for each such constructor (`C` below;
`[C_]` is the constructor's name, omitted for a structure, whose lemmas
take `{s : T}` and name its projections, in the tag, address and field
lemmas, unless one is private, `T` is a class, or a non-`Prop` field's
type depends on an earlier field; otherwise, and in
`leanMk`, they take the constructor's arguments):

- `T.leanTag_C`: from `p ⇝[A; view] C y…`, `view (p + 7) = some tag`;
- `T.leanAddr_C`: `ObjAddrOK A p size`, the object's aligned extent;
- `T.leanField_[C_]f`: for an object field, the word at its offset holds a
  value below `2 ^ 64` that represents the field (`q ⇝[A; view] y`); for a
  `usize` or scalar field, its bytes, and a heap in which they represent
  it; and `T.leanField_[C_]f_of_word` / `_of_bytes`: any word (bytes)
  read there represents it, given (for a word) `q < 2 ^ 64`, since
  `WordAt` sees only the low eight bytes, or (for bytes) the field's
  exact length, since `BytesAt` holds of any prefix. The scalar forms give only *some* heap in
  which the bytes represent the field, not one tied to the view: enough
  for the builtin scalars, whose `repr` reads no heap. If two fields'
  names collide (`x` and `x_of_word`, say), that field's are named
  `T.leanFieldIdx_<cidx>_<i>` and `T.leanFieldIdx_<cidx>_<i>_of_word`
  (or `_of_bytes`) instead, `i` the field's index (and
  likewise `leanTagIdx_<cidx>` and so on for the other lemmas, with
  `'`s added if a fallback is taken too);
- `T.leanMk_C`: an object at `w` with the tag, object-field count and
  scalar-area size, whose fields represent `y…`, represents `C y…`;
- `T.leanInv_C`, for each constructor (object or nullary) of such a
  type with several constructors, any number of them (but no object
  constructor of index 256 or more, whose tag byte would not be its
  index): from `p ⇝[A; view] x`, for an object
  constructor `¬ IsScalar p` and the tag byte at `p + 7` (a scalar's
  view may hold any byte there), and for a nullary one `p = box cidx`,
  `x = C y…`. Each is one step from the private helper
  `T.leanCtorWord` (what the word shows of `T.ctorIdx x`, proved by one
  match) and Lean's `C.elim`; for a type declared with `set_option
  genCtorIdx false`, which has neither, each matches on every
  constructor instead, so their total size is quadratic in the
  constructors.

And: the `LeanRepr.Local` instance
`T.leanLocal` (unless `set_option deriving.leanRepr.local false`, for a
type whose new instance would change instance resolution elsewhere) and
`T.leanFrame`, its proof, which needs
each non-recursive object field's type to have a `Local` instance (for
the `LeanRepr` instance the representation uses; in a module, a private
one will do, as only the proofs use it) and each scalar field's `repr`,
at the values its bytes give, to unfold to a proposition that reads no
heap (a scalar type's own `Local` instance is neither needed nor enough,
as `Local` speaks only of `boxed`) (and which, like the update lemmas, takes `[LeanRepr.Local α]` for
each parameter `α` that a relevant field's type mentions, even where that
field's own instance does not need it); and, for a structure without
a recursive field, `T.leanSet_f`, with any number of fields, for each
object field `f` no other field's type depends on: overwriting field `f`
of an unshared object (`Uniq`, `RCSound`, `Ref`) with a word `q`
representing `v`, other than the object's own address (`q ≠ p`:
exclusivity rules out references to `p` in the old heap, not storing `p`
itself), gives `{ s with f := v }` (for a structure with an instance
parameter, the constructor applied to `v` and the other projections).
Each is one step from the private helpers `T.leanConjs` (the
representation's conjuncts, with the object field each reads) and
`T.leanConjsLocal` (their locality), so their total size grows only with
their statements (each of which names every field). (Where those helpers
are not generated because of a private instance, below, each update
lemma has a direct proof instead, which names every field.)

A field "depends" on another when its type changes, up to definitional
equality, with the other's value (an argument an `abbrev` or a definition
ignores is no dependency). The generated declarations get a recursion
depth and heartbeat budget scaled with the number of constructors and of
fields (from the defaults, or the current values if larger), since a
construction's proof and the locality proof's match grow with them. Like
any theorem, a lemma takes the section's instance variables (`variable
[LeanRepr C]`) and `include`d ones, those it does not use without the
unused-variable linter's warning (and `leanLocal`, which passes
`leanFrame` no `include`d variable, is dropped if one is not an instance
it finds).

Not generated, by design (and checked before any is elaborated):
- in a module, a lemma whose statement names what is not imported
  publicly where it is declared (a public declaration's statement sees
  only public imports; its proof may use private ones): `ValueAt` and the
  byte-reader vocabulary of `LeanObjectModel.PointsTo` for the tag,
  address, field and inversion lemmas; `RCSound`, `Uniq` and `Ref` for
  the update lemmas; `Footprint` and `SameShape` for `leanFrame`;
  `LeanRepr.Local` for the instance (`leanMk` needs only
  `LeanObjectModel.Repr.Derive`'s); and every lemma but `leanMk` when
  `LeanObjectModel.CtorFields`, which their proofs use, is not imported;
- `leanFrame`, `leanLocal` and the update lemmas when a non-recursive
  object field's type has no `LeanRepr.Local` instance or a scalar
  field's `repr` reads the heap (for a wrapper, its `LeanRepr.Local`
  instance when its field's type has none);
- the update lemma of a field another field's type depends on.

In a module, when a field type's `LeanRepr` instance found in the public
scope differs from the one found privately (a private instance
shadowing a public one), the private helpers are not generated, since
they would see the other one: `leanFrame`, the update lemmas and the
inversions then take the slower direct proofs.

Any other lemma (or the instance) that does not elaborate is an error,
naming the type and the lemma: a bug of the handler. The exceptions are a
lemma about a constructor with an instance-implicit field or a field
whose type is a class (a local instance the later fields'
representations may use; and `leanFrame` and `leanLocal` for a type with
such a constructor); every lemma of a type with an instance parameter
(the lemmas bind the parameters untyped, as `{i}`, which is no local
instance for the statement, and a structure with a private field states
an update with `{ s with … }`, which finds the instance again); and every
lemma of a type whose field instances differ between the public and
private scope (as above): such a lemma is dropped if it does not
elaborate. `set_option
deriving.leanRepr.lemmas.lenient true` drops every lemma that does not
elaborate, with its errors, instead.

`set_option deriving.leanRepr.lemmas false` leaves out every lemma and
the `Local` instance (the base handler's output only), for a module that
declares its own under those names.

Use: in a non-module file, `import LeanObjectModelDerive`; in a module, `public
import LeanObjectModel` and `meta import LeanObjectModelDerive` (the handler
runs at compile time only). Then `deriving LeanRepr` (or `deriving instance
LeanObjectModel.LeanRepr for T`) adds `LeanRepr` and `LeanReprDec` instances,
and the lemmas. The definitions and instances need only
`LeanObjectModel.Repr.Derive`; the lemmas, the imports listed above.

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

/-- The `ScalarKind` of a layout's scalar field type, and its size. -/
def scalarKind (ty : Expr) : TermElabM (TSyntax `term × Nat) := do
  if ty == irU8 then return (← `(LeanObjectModel.ScalarKind.u8), 1)
  else if ty == irU16 then return (← `(LeanObjectModel.ScalarKind.u16), 2)
  else if ty == irU32 then return (← `(LeanObjectModel.ScalarKind.u32), 4)
  else if ty == irU64 then return (← `(LeanObjectModel.ScalarKind.u64), 8)
  else if ty == irF32 then return (← `(LeanObjectModel.ScalarKind.f32), 4)
  else if ty == irF64 then return (← `(LeanObjectModel.ScalarKind.f64), 8)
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

/-- Instance binders `[LeanRepr.Local α]` for the same parameters as
`instBinders`, for the generated `LeanRepr.Local` instance and the
update lemmas. -/
def localBinders (indVal : InductiveVal) (argNames : Array Name) (used : Array Bool) :
    TermElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) :=
  forallBoundedTelescope indVal.type indVal.numParams fun xs _ => do
    let mut bs := #[]
    for i in [0:xs.size] do
      let ty ← whnf (← inferType xs[i]!)
      if ty == .sort 1 && used.getD i false then
        bs := bs.push (← `(bracketedBinder| [LeanObjectModel.LeanRepr.Local $(mkIdent argNames[i]!)]))
    return bs

/-- What a constructor's field is, for the generated definitions. -/
inductive Field where
  | erased
  /-- An object field at index `i`; `recursive` if its type is the type being derived. -/
  | object (i : Nat) (recursive : Bool)
  /-- A `usize` or scalar field of kind `k` (of `size` bytes) at byte offset `off` of the
  scalar area. -/
  | scalar (k : TSyntax `term) (size off : Nat)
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
  /-- Each field's binder name in the constructor's type. -/
  names : Array Name
  /-- For each field, whether another field's type mentions it. -/
  dependedOn : Array Bool
  /-- Whether a field is instance-implicit (a local instance for the later fields). -/
  instField : Bool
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
    let (types, dependedOn, instField) ← forallTelescopeReducing cinfo.type fun xs _ => do
      let fs := xs.extract cinfo.numParams xs.size
      let types ← fs.mapM fun x => do
        let ty ← instantiateMVars (← whnfR (← inferType x))
        let ps := (List.range cinfo.numParams).toArray.filter fun j => ty.containsFVar xs[j]!.fvarId!
        return (ty, ps, (← x.fvarId!.getDecl).userName)
      -- (Each type with its reducible definitions unfolded, so that an
      -- argument an `abbrev` ignores is no dependency.)
      let tys ← fs.mapM fun x => do
        Meta.transform (← instantiateMVars (← inferType x)) (pre := fun e => return .continue (← whnfR e))
      -- (And an argument a definition ignores: the type is unchanged, up to
      -- definitional equality, by substituting another value.)
      let dependedOn ← (List.range fs.size).toArray.mapM fun i => do
        (List.range fs.size).anyM fun i' => do
          unless i' != i && tys[i']!.containsFVar fs[i]!.fvarId! do return false
          let ty ← instantiateMVars (← inferType fs[i']!)
          withLocalDeclD `z (← inferType fs[i]!) fun z => do
            return !(← isDefEq ty (ty.replaceFVar fs[i]! z))
      -- (A field whose type is a class is a local instance for the later
      -- fields, whatever its binder.)
      let instField ← fs.anyM fun x => do
        return (← x.fvarId!.getDecl).binderInfo.isInstImplicit || (← isClass? (← inferType x)).isSome
      return (types, dependedOn, instField)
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
        | .usize j => pure (.scalar (← `(LeanObjectModel.ScalarKind.u64)) 8 (8 * (j - info.size)))
        | .scalar _ off ty =>
          let (k, sz) ← scalarKind ty
          pure (.scalar k sz (8 * info.usize + off))
        | .void => throwError "deriving LeanRepr: field {i + 1} of `{c}` has type `void`, which is not supported"
        | .spilled .. => throwError "deriving LeanRepr: `{c}` has more than `LEAN_MAX_CTOR_NUM_OBJS` object fields; spilled fields are not supported"
      if recursive && !(f matches .object ..) then
        throwError "deriving LeanRepr: the recursive field {i + 1} of `{c}` is not an object field"
      fields := fields.push f
    return { name := c, cidx := info.cidx, size := info.size,
             scSize := 8 * info.usize + info.ssize, fields, params := types.map (·.2.1),
             names := types.map (·.2.2), dependedOn, instField }

/-- `@C _ ... _ x₁ ... xₙ`, with `_` for the parameters and erased fields. -/
def ctorPattern (indVal : InductiveVal) (c : Ctor) :
    TermElabM (TSyntax `term × Array Ident) := do
  let mut args : Array (TSyntax `term) := #[]
  for _ in [0:indVal.numParams] do args := args.push (← `(_))
  let mut vars := #[]
  for i in [0:c.fields.size] do
    -- (Fresh: a `match_pattern` definition `x0` in scope is no binder.)
    let v := mkIdent (← MonadQuotation.addMacroScope (Name.mkSimple s!"x{i}"))
    vars := vars.push v
    match c.fields[i]! with
    | .erased => args := args.push (← `(_))
    | _ => args := args.push v
  return (← `(@$(mkCIdent c.name) $args*), vars)

/-- The conjuncts of `T.leanBoxed` for a constructor object, one per
relevant field, over the object's fields `objs` and scalar area `sc`. -/
def boxedConj (boxedFn : Ident) (c : Ctor) (vars : Array Ident) (H : Ident) :
    TermElabM (Array (TSyntax `term)) := do
  let objs := mkIdent `objs
  let sc := mkIdent `sc
  let mut conj := #[]
  for i in [0:c.fields.size] do
    let x := vars[i]!
    match c.fields[i]! with
    | .erased => pure ()
    | .object j false => conj := conj.push (← `(LeanObjectModel.LeanRepr.boxed $H $x (List.getD $objs $(quote j) 0)))
    | .object j true => conj := conj.push (← `($boxedFn $H $x (List.getD $objs $(quote j) 0)))
    | .scalar k _ off =>
      conj := conj.push (← `(LeanObjectModel.LeanRepr.repr $H $x (LeanObjectModel.scalarField $k $sc $(quote off))))
  return conj

/-- The body of `T.leanBoxed` for one constructor. -/
def boxedBody (boxedFn : Ident) (c : Ctor) (vars : Array Ident) (H w : Ident) :
    TermElabM (TSyntax `term) := do
  if c.size == 0 && c.scSize == 0 then
    return ← `($w = LeanObjectModel.box $(quote c.cidx))
  `(LeanObjectModel.CtorObjAt $H $w $(quote c.cidx) $(quote c.size) $(quote c.scSize)
      fun ($(mkIdent `objs) : List Nat) ($(mkIdent `sc) : List UInt8) =>
        $(← mkAnd (← boxedConj boxedFn c vars H)))

/-- The body of `T.leanDecBoxed` for one constructor: the decision of
`boxedBody`'s proposition `body`. For a constructor object of more than
16 conjuncts, the conjunction's decision is built explicitly, conjunct by conjunct (instance
search on a conjunction of more than about 24 fields exceeds
`synthInstance.maxSize`), and given as the local instance that
`CtorObjAt`'s instance needs. -/
def decBodyOf (boxedFn : Ident) (c : Ctor) (vars : Array Ident) (H : Ident)
    (body : TSyntax `term) : TermElabM (TSyntax `term) := do
  -- (Up to 16 conjuncts, by instance search on the whole, as before: a
  -- user's instance for the whole conjunction may then apply.)
  if (c.size == 0 && c.scSize == 0) || (c.fields.filter (!· matches .erased)).size ≤ 16 then
    return ← `(inferInstanceAs (Decidable $body))
  let objs := mkIdent `objs
  let sc := mkIdent `sc
  let conj ← boxedConj boxedFn c vars H
  let last ← if conj.isEmpty then `(instDecidableTrue) else `(inferInstance)
  let dec ← conj.pop.foldrM (fun _ acc => `(@instDecidableAnd _ _ inferInstance $acc)) last
  `(@LeanObjectModel.instDecidableCtorObjAt _ _ _ _ _ (fun ($objs : List Nat) ($sc : List UInt8) =>
      $(← mkAnd conj)) fun $objs $sc => $dec)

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

/-- `h.2.2.1`: conjunct `i` of `m` right-nested conjuncts (as `mkAnd`
builds them). -/
def conjProj (h : TSyntax `term) (i m : Nat) : TermElabM (TSyntax `term) := do
  let mut t := h
  for _ in [0:i] do t ← `(($t).2)
  if i + 1 < m then t ← `(($t).1)
  return t

/-- The conjunct of each relevant field (`none` for an erased one), and
their number. -/
def conjIdx (c : Ctor) : Array (Option Nat) × Nat := Id.run do
  let mut out := #[]
  let mut k := 0
  for f in c.fields do
    match f with
    | .erased => out := out.push none
    | _ => out := out.push (some k); k := k + 1
  return (out, k)

/-- A field's name in lemma names: its binder name, or `f{i}`. -/
def fieldLabel (c : Ctor) (i : Nat) : String :=
  match c.names[i]! with
  | .str .anonymous s => if c.names[i]!.hasMacroScopes then s!"f{i}" else s
  | _ => s!"f{i}"

/-- The constructor's last name component. -/
def ctorLabel (c : Ctor) : String :=
  match c.name with
  | .str _ s => s
  | _ => s!"c{c.cidx}"

/-- `align8 n`. -/
def align8' (n : Nat) : Nat := (n + 7) / 8 * 8

/-- The anonymous-constructor proof of a constructor fact at `w` whose
object is `hdr`, `objs`, `sc`, from the facts `hw`, `hH`, `ht`, `ho`,
`hl`, `hs` and the conjuncts. -/
def ctorProof (hw hdr objs sc hH ht ho hl hs : TSyntax `term) (cs : Array (TSyntax `term)) :
    TermElabM (TSyntax `term) := do
  let cs ← if cs.isEmpty then pure #[← `(trivial)] else pure cs
  `(⟨$hw, $hdr, $objs, $sc, $hH, $ht, $ho, $hl, $hs, $cs,*⟩)

/-- A generated lemma (or helper, or the `LeanRepr.Local` instance), with
when it is not generated. -/
structure OptCmd where
  /-- The declaration's name, for messages. -/
  name : Name
  /-- A documented reason it is not generated: it is not elaborated. -/
  skip : Option MessageData := none
  /-- A documented reason it may not elaborate: it is dropped if it does not. -/
  mayFail : Option MessageData := none
  /-- The generated declarations it uses: it is not generated without them. -/
  deps : Array Name := #[]
  /-- A private helper. -/
  helper : Bool := false
  /-- Whether it uses `leanFrame` without passing the section's `include`d
  variables (which it takes): not generated with any. -/
  framed : Bool := false
  cmd : Command

/-- `none` if every constant of `names` is visible where a generated
declaration of the given visibility is elaborated (in a module, a public
statement sees only what is imported publicly), else the reason. -/
def notVisible (isPublic : Bool) (names : List Name) : TermElabM (Option MessageData) := do
  let env := (← getEnv).setExporting isPublic
  match names.find? (!env.contains ·) with
  | some n => return some m!"`{n}` is not imported{
      if ((← getEnv).setExporting false).contains n then " publicly" else ""}"
  | none => return none

/-- `LeanRepr.Local ty`, its `LeanRepr` instance found. (`mkAppM` would
leave the instance argument out: it is after the last explicit one.) -/
def mkLocal (ty : Expr) : MetaM Expr := do
  instantiateMVars (← mkAppOptM ``LeanObjectModel.LeanRepr.Local #[ty, none])

/-- `k` with an instance `[LeanRepr.Local α]` for each parameter `α` of
`ps` that `used` marks. -/
def withLocalInsts {α : Type} (ps : Array Expr) (used : Array Bool) (k : TermElabM α)
    (j : Nat := 0) : TermElabM α := do
  if h : j < ps.size then
    if used.getD j false && (← whnf (← inferType ps[j])) == .sort 1 then
      withLocalDecl `instLocal .instImplicit (← mkLocal ps[j]) fun _ =>
        withLocalInsts ps used k (j + 1)
    else withLocalInsts ps used k (j + 1)
  else k
termination_by ps.size - j

/-- `k` in the telescope of constructor `c`'s type, with an instance
`[LeanRepr α]` for each parameter `α` that `used` marks, as the base
definitions have them: the parameters and fields, and a function adding
the `[LeanRepr.Local α]` instances the locality proofs also have. (Each
field's representation is the one found without the latter.) -/
def inCtor {α : Type} (indVal : InductiveVal) (c : Name) (used : Array Bool)
    (k : Array Expr → Array Expr → (TermElabM Bool → TermElabM Bool) → TermElabM α) :
    TermElabM α := do
  let cinfo ← getConstInfoCtor c
  forallTelescopeReducing cinfo.type fun xs _ => do
    let ps := xs.extract 0 indVal.numParams
    let rec go (j : Nat) : TermElabM α := do
      if h : j < ps.size then
        if used.getD j false && (← whnf (← inferType ps[j])) == .sort 1 then
          withLocalDecl `inst .instImplicit (← mkAppM ``LeanObjectModel.LeanRepr #[ps[j]]) fun _ =>
            go (j + 1)
        else go (j + 1)
      else k ps (xs.extract indVal.numParams xs.size) (withLocalInsts ps used)
    go 0

/-- Whether a type has a `LeanRepr.Local` instance (for its `LeanRepr`
instance in the current scope), in the scope of the proofs, which may use
a private one. -/
def hasLocal (ty : Expr) (withLoc : TermElabM Bool → TermElabM Bool) : TermElabM Bool := do
  try
    let cls ← mkLocal ty
    withLoc do return (← withExporting (isExporting := false) (synthInstance? cls)).isSome
  catch _ => return false

/-- Why the locality proof (`leanFrame`, the `LeanRepr.Local` instance)
and the update lemmas cannot be proved, if they cannot: a non-recursive
object field whose type has no `LeanRepr.Local` instance, or a scalar
field whose `repr` reads the heap (does not unfold to the same
proposition at any two heaps). -/
def localWhy (indVal : InductiveVal) (cs : Array Ctor) (used : Array Bool) :
    TermElabM (Option MessageData) := do
  unless ((← getEnv).setExporting false).contains ``LeanObjectModel.LeanRepr.Local do
    return some m!"`LeanObjectModel.LeanRepr.Local` is not imported"
  for c in cs do
    let why ← inCtor indVal c.name used fun _ fs withLoc => do
      for i in [0:c.fields.size] do
        let x := fs[i]!
        let ty ← instantiateMVars (← inferType x)
        match c.fields[i]! with
        | .object _ false =>
          unless ← hasLocal ty withLoc do
            return some m!"the type of field {i + 1} of `{c.name}` has no `LeanRepr.Local` instance:{indentD (← ppExpr ty)}"
        | .scalar k _ off =>
          -- (At the values the field's bytes give, as the conjunct reads it.)
          let free ← try
              let k ← Term.elabTerm k (some (mkConst ``LeanObjectModel.ScalarKind))
              withLocalDeclD `H (mkConst ``LeanObjectModel.LeanHeap) fun H =>
              withLocalDeclD `H' (mkConst ``LeanObjectModel.LeanHeap) fun H' =>
              withLocalDeclD `sc (mkApp (mkConst ``List [0]) (mkConst ``UInt8)) fun sc => do
                let b ← mkAppM ``LeanObjectModel.scalarField #[k, sc, mkNatLit off]
                isDefEq (← mkAppM ``LeanObjectModel.LeanRepr.repr #[H, x, b])
                  (← mkAppM ``LeanObjectModel.LeanRepr.repr #[H', x, b])
            catch _ => pure false
          unless free do
            return some m!"the representation of field {i + 1} of `{c.name}` reads the heap:{indentD (← ppExpr ty)}"
        | _ => pure ()
      return none
    if why.isSome then return why
  return none

/-- In a module's public scope, why the private helpers could find another
`LeanRepr` instance for a field than the public representation does, if
they could: one that only the private scope sees. -/
def instMismatch (indVal : InductiveVal) (cs : Array Ctor) (used : Array Bool) (isPublic : Bool) :
    TermElabM (Option MessageData) := do
  unless isPublic && (← getEnv).header.isModule do return none
  for c in cs do
    let why ← inCtor indVal c.name used fun _ fs _ => do
      for i in [0:c.fields.size] do
        if c.fields[i]! matches .erased | .object _ true then continue
        let cls ← mkAppM ``LeanObjectModel.LeanRepr #[← inferType fs[i]!]
        let pub? ← withExporting (isExporting := true) (synthInstance? cls)
        let priv? ← withExporting (isExporting := false) (synthInstance? cls)
        match pub?, priv? with
        | some a, some b => unless ← withExporting (isExporting := false) (isDefEq a b) do
            return some m!"field {i + 1} of `{c.name}` has a `LeanRepr` instance that only the private scope sees"
        | _, _ => pure ()
      return none
    if why.isSome then return why
  return none

/-- The lemmas for a type of constructor objects (one with a constructor
holding relevant fields): through a view, each object constructor's tag
byte and address, and each relevant field's word or bytes; the inversion
(for more than one constructor); the construction of each object
constructor at the heap level; the `LeanRepr.Local` instance and its
proof; for a structure, the in-place update of each object field; and
their private helpers. Each with when it is not generated (`OptCmd`). -/
def lemmaCmds (indVal : InductiveVal) (cs : Array Ctor) (argNames : Array Name)
    (implicits reprB localB : Array (TSyntax ``Parser.Term.bracketedBinder)) (tApp : TSyntax `term)
    (localOn : Bool) (used : Array Bool) (isPublic : Bool) :
    TermElabM (Array OptCmd) := do
  let T := indVal.name
  let env ← getEnv
  -- When each group of declarations is not generated (the module
  -- documentation's list): their statements' vocabulary not visible, their
  -- proofs' (`LeanObjectModel.CtorFields`) not imported, or the fields not
  -- local.
  let proofWhy : Option MessageData :=
    if (env.setExporting false).contains ``LeanObjectModel.CtorObjAt.set_conjs then none
    else some m!"`LeanObjectModel.CtorFields` is not imported"
  let viewSkip := (← notVisible isPublic [``LeanObjectModel.ValueAt, ``LeanObjectModel.WordAt,
    ``LeanObjectModel.BytesAt, ``LeanObjectModel.ObjAddrOK, ``LeanObjectModel.ByteReader,
    ``LeanObjectModel.AddrProfile]) <|> proofWhy
  let localVis ← notVisible isPublic [``LeanObjectModel.LeanRepr.Local]
  let lw ← if localVis.isSome then pure localVis else localWhy indVal cs used
  let frameSkip := (← notVisible isPublic [``LeanObjectModel.Footprint, ``LeanObjectModel.SameShape]) <|>
    proofWhy <|> lw
  let setSkip := (← notVisible isPublic [``LeanObjectModel.RCSound, ``LeanObjectModel.Uniq,
    ``LeanObjectModel.Ref]) <|> proofWhy <|> lw
  -- The conjunct helpers (`leanConjs`, private) must find the fields'
  -- `LeanRepr` instances the (public) representation found.
  let mis ← instMismatch indVal cs used isPublic
  let helperSkip := proofWhy <|> lw <|> mis
  let instParam ← forallBoundedTelescope indVal.type indVal.numParams fun xs _ =>
    xs.anyM fun x => return (← x.fvarId!.getDecl).binderInfo.isInstImplicit
  -- (The generated lemmas bind the parameters untyped, as `{i}`, which is no
  -- local instance until its type is known: a field type's representation
  -- that needs one is not found in the statement.)
  let paramMay : Option MessageData :=
    if instParam then some m!"`{T}` has an instance parameter, bound untyped" else none
  let instMay (c : Ctor) : Option MessageData :=
    (if c.instField then some m!"`{c.name}` has an instance-implicit field, a local instance \
      the fields' representations may use" else none) <|>
    paramMay <|> mis
  let anyInst : Option MessageData := ((cs.find? (·.instField)).bind instMay) <|> paramMay <|> mis
  let nm (n : String) : Name := T ++ Name.mkSimple n
  let isStruct := isStructure env T && cs.size == 1
  let root (s : String) := mkIdent (`_root_ ++ T ++ Name.mkSimple s)
  let ref (s : String) := mkIdent (T ++ Name.mkSimple s)
  let params : Array (TSyntax `term) := (argNames.extract 0 indVal.numParams).map (⟨mkIdent ·⟩)
  let view := mkIdent `view
  -- The address profile; renamed if a type parameter is already called `A`.
  let prof := mkIdent (if argNames.contains `A then `A_prof else `A)
  let p := mkIdent `p
  let h := mkIdent `h
  let sV := mkIdent `s
  let vb : Array (TSyntax ``Parser.Term.bracketedBinder) :=
    #[← `(bracketedBinder| {$prof : LeanObjectModel.AddrProfile}),
      ← `(bracketedBinder| {$view : LeanObjectModel.ByteReader}), ← `(bracketedBinder| {$p : Nat})]
  let base := implicits ++ reprB
  let mut out : Array OptCmd := #[]
  -- The constructors with conjunct helpers: index, `leanConjs`'s and `leanConjsLocal`'s names.
  let mut conjHelpers : Array (Nat × String × String) := #[]
  let structFields := if isStruct then getStructureFields env T else #[]
  -- A structure's lemmas are stated with its projections, unless one is
  -- private (or missing): then, like an inductive's, with the constructor.
  let projs : Array Name := structFields.filterMap (getProjFnForField? env T ·)
  -- (A class's projections take the receiver instance-implicitly.)
  -- (A field whose type depends on an earlier one would get its instance
  -- found again at the projection, possibly a different one than the
  -- representation's, found at the constructor's binder.)
  let dependent ← if isStruct then
      forallTelescopeReducing (← getConstInfoCtor cs[0]!.name).type fun xs _ => do
        let fs := xs.extract indVal.numParams xs.size
        let mut dep := false
        for i in [0:fs.size] do
          let ty ← inferType fs[i]!
          if !(← isProp ty) && (fs.extract 0 i).any (ty.containsFVar ·.fvarId!) then dep := true
        return dep
    else pure false
  -- (A directly recursive structure's representation does not unfold at a
  -- variable.)
  let useProj := isStruct && !isClass env T && !dependent && projs.size == structFields.size &&
    !projs.any isPrivateName && !cs[0]!.fields.any (· matches .object _ true)
  -- The lemmas' names. Each has a preferred name and an index-based
  -- fallback: the preferred one is used unless it is preferred for two
  -- lemmas, exists already, or is taken; a fallback that is taken gets
  -- `'`s. A field's read and its converse are named together.
  let fieldNames (c : Ctor) (i : Nat) : Array String :=
    let b := "leanField_" ++ (if isStruct then "" else ctorLabel c ++ "_") ++ fieldLabel c i
    match c.fields[i]! with
    | .object .. => #[b, b ++ "_of_word"]
    | .scalar .. => #[b, b ++ "_of_bytes"]
    | .erased => #[]
  let objCtors := cs.filter fun c => !(c.size == 0 && c.scSize == 0)
  let preferred : Array String :=
    objCtors.flatMap (fun c =>
      #["leanTag_" ++ ctorLabel c, "leanAddr_" ++ ctorLabel c, "leanMk_" ++ ctorLabel c] ++
      (List.range c.fields.size).toArray.flatMap fun i =>
        if (conjIdx c).1[i]!.isSome then fieldNames c i else #[]) ++
    (if cs.size ≥ 2 then cs.map ("leanInv_" ++ ctorLabel ·) ++ #["leanCtorWord"] else #[]) ++
    (if isStruct then #["leanConjs", "leanConjsLocal"] else
      objCtors.flatMap fun c => #[s!"leanConjs_{c.cidx}", s!"leanConjsLocal_{c.cidx}"]) ++
    (if isStruct then (List.range (cs[0]!.fields.size)).toArray.map
      (fun i => "leanSet_" ++ fieldLabel cs[0]! i) else #[]) ++ #["leanFrame", "leanLocal"]
  let mut taken : Array String := #["leanBoxed", "leanDom", "leanDecBoxed", "leanCidx"]
  -- (In a private scope the theorems get private names.)
  let bad (taken : Array String) (n : String) : Bool :=
    taken.contains n || env.contains (T ++ Name.mkSimple n) ||
      env.contains (mkPrivateName env (T ++ Name.mkSimple n))
  let pick (taken : Array String) (prefs fbs : Array String) : Array String :=
    if prefs.any fun n => (preferred.filter (· == n)).size > 1 || bad taken n then
      Id.run do
        let mut ns := fbs
        for _ in [0:64] do
          if !ns.any (bad taken) then break
          ns := ns.map (· ++ "'")
        return ns
    else prefs
  for c in cs do
    if c.size == 0 && c.scSize == 0 then continue
    let (cidx, idx) := (conjIdx c, c.fields.size)
    let (ci, m) := cidx
    let nTag := (pick taken #["leanTag_" ++ ctorLabel c] #[s!"leanTagIdx_{c.cidx}"])[0]!
    taken := taken.push nTag
    let nAddr := (pick taken #["leanAddr_" ++ ctorLabel c] #[s!"leanAddrIdx_{c.cidx}"])[0]!
    taken := taken.push nAddr
    let t := quote c.cidx
    let n := quote c.size
    let sz := quote c.scSize
    -- The value, its binders, and each field's value.
    let ys : Array Ident := (List.range idx).toArray.map fun i => mkIdent (Name.mkSimple s!"y{i}")
    let ctorApp ← `(@$(mkCIdent c.name) $params* $ys*)
    let (val, valB, fv) ← if useProj then do
        let fv ← (List.range idx).toArray.mapM fun i =>
          `(@$(mkCIdent projs[i]!) $params* $sV)
        pure ((⟨sV⟩ : TSyntax `term), #[← `(bracketedBinder| {$sV : $tApp})], fv)
      else do
        let bs ← ys.mapM fun y => `(bracketedBinder| {$y : _})
        pure (ctorApp, bs, ys.map (⟨·⟩))
    -- `hb` for the whole object, and for conjunct `k`.
    -- (A structure's representation unfolds at a variable, by structure eta.)
    let hbAll ← `(fun _ h => h)
    let hbConj (k : Nat) : TermElabM (TSyntax `term) := do
      let proj ← conjProj (← `(hP)) k m
      `(fun _ h => LeanObjectModel.CtorObjAt.mono h fun _ _ _ _ hP => $proj)
    let hv ← `(LeanObjectModel.ValueAt $prof $view $p $val)
    -- The tag byte and the address.
    out := out.push { name := nm nTag, skip := viewSkip, mayFail := instMay c, deps := #[], cmd := (← `(
      /-- The tag byte, at `p + 7`, through the view. -/
      theorem $(root nTag) $(base ++ vb ++ valB):bracketedBinder* ($h : $hv) :
          $view ($p + 7) = some (UInt8.ofNat $t) :=
        LeanObjectModel.ValueAt.ctor_tag (t := $t) (n := $n) (s := $sz) $hbAll $h)) }
    out := out.push { name := nm nAddr, skip := viewSkip, mayFail := instMay c, deps := #[], cmd := (← `(
      /-- The object's address and extent. -/
      theorem $(root nAddr) $(base ++ vb ++ valB):bracketedBinder* ($h : $hv) :
          LeanObjectModel.ObjAddrOK $prof $p $(quote (align8' (8 + 8 * c.size + c.scSize))) :=
        LeanObjectModel.ValueAt.ctor_addr (t := $t) (n := $n) (s := $sz) $hbAll $h)) }
    -- Each relevant field.
    for i in [0:idx] do
      let some k := ci[i]! | continue
      let ns := pick taken (fieldNames c i)
        (#[s!"leanFieldIdx_{c.cidx}_{i}"].flatMap fun b => match c.fields[i]! with
          | .object .. => #[b, b ++ "_of_word"]
          | _ => #[b, b ++ "_of_bytes"])
      taken := taken ++ ns
      let name := ns[0]!
      let name' := ns[1]!
      let hb ← hbConj k
      match c.fields[i]! with
      | .erased => pure ()
      | .object j _ =>
        let a := quote (8 + 8 * j)
        out := out.push { name := nm name, skip := viewSkip, mayFail := instMay c, deps := #[], cmd := (← `(
          /-- An object field: the word at its offset holds it, through the view. -/
          theorem $(root name) $(base ++ vb ++ valB):bracketedBinder* ($h : $hv) :
              ∃ q, LeanObjectModel.WordAt $view ($p + $a) q ∧ q < 2 ^ 64 ∧
                LeanObjectModel.ValueAt $prof $view q $(fv[i]!) :=
            LeanObjectModel.ValueAt.ctor_field (t := $t) (n := $n) (s := $sz) (j := $(quote j)) $hb
              (by decide) rfl $h)) }
        out := out.push { name := nm name', skip := viewSkip, mayFail := instMay c, deps := #[], cmd := (← `(
          /-- Any word below `2 ^ 64` read at an object field's offset holds it. -/
          theorem $(root name') $(base ++ vb ++ valB):bracketedBinder*
              {q : Nat} ($h : $hv) (hw : LeanObjectModel.WordAt $view ($p + $a) q) (hq : q < 2 ^ 64) :
              LeanObjectModel.ValueAt $prof $view q $(fv[i]!) :=
            LeanObjectModel.ValueAt.ctor_field_of_word (t := $t) (n := $n) (s := $sz) (j := $(quote j))
              $hb (by decide) rfl $h hw hq)) }
      | .scalar kk ksz off =>
        let a := quote (8 + 8 * c.size + off)
        out := out.push { name := nm name, skip := viewSkip, mayFail := instMay c, deps := #[], cmd := (← `(
          /-- A scalar field: the bytes at its offset encode it, through the view. -/
          theorem $(root name) $(base ++ vb ++ valB):bracketedBinder* ($h : $hv) :
              ∃ bs : List UInt8, bs.length = $(quote ksz) ∧ LeanObjectModel.BytesAt $view ($p + $a) bs ∧
                ∃ H, LeanObjectModel.LeanRepr.repr H $(fv[i]!)
                  (LeanObjectModel.ScalarKind.abiVal $kk (LeanObjectModel.ofLeBytes bs)) :=
            LeanObjectModel.ValueAt.ctor_scalar (t := $t) (n := $n) (s := $sz) (k := $kk)
              (off := $(quote off)) $hb (by decide) rfl $h)) }
        out := out.push { name := nm name', skip := viewSkip, mayFail := instMay c, deps := #[], cmd := (← `(
          /-- Any bytes of the field's size read at its offset encode it. -/
          theorem $(root name') $(base ++ vb ++ valB):bracketedBinder*
              {bs : List UInt8} ($h : $hv) (hbs : LeanObjectModel.BytesAt $view ($p + $a) bs)
              (hl : bs.length = $(quote ksz)) :
              ∃ H, LeanObjectModel.LeanRepr.repr H $(fv[i]!)
                (LeanObjectModel.ScalarKind.abiVal $kk (LeanObjectModel.ofLeBytes bs)) :=
            LeanObjectModel.ValueAt.ctor_scalar_of_bytes (t := $t) (n := $n) (s := $sz) (k := $kk)
              (off := $(quote off)) $hb (by decide) rfl $h hbs hl)) }
    -- Construction, at the heap level.
    let qs : Array Ident := (List.range c.size).toArray.map fun j => mkIdent (Name.mkSimple s!"q{j}")
    let Hh := mkIdent `H
    let w := mkIdent `w
    let hdr := mkIdent `hdr
    let sc := mkIdent `sc
    let mut hyps : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
    let mut conjPfs : Array (TSyntax `term) := #[]
    let labels := (List.range idx).toArray.map (fieldLabel c ·)
    let dupLabels := labels.any fun l => (labels.filter (· == l)).size > 1
    for i in [0:idx] do
      let hi := mkIdent (Name.mkSimple (if dupLabels then s!"h{i}" else s!"h_{labels[i]!}"))
      match c.fields[i]! with
      | .erased => pure ()
      | .object j _ =>
        hyps := hyps.push (← `(bracketedBinder| ($hi : LeanObjectModel.LeanRepr.boxed $Hh $(ys[i]!) $(qs[j]!))))
        conjPfs := conjPfs.push hi
      | .scalar kk _ off =>
        hyps := hyps.push (← `(bracketedBinder| ($hi : LeanObjectModel.LeanRepr.repr $Hh $(ys[i]!)
          (LeanObjectModel.scalarField $kk $sc $(quote off)))))
        conjPfs := conjPfs.push hi
    let qsT : Array (TSyntax `term) := qs.map (⟨·⟩)
    let pf ← ctorProof (← `(hw)) hdr (← `([$qsT,*])) sc (← `(hH)) (← `(ht)) (← `(ho)) (← `(rfl))
      (← `(hsc)) conjPfs
    let ysB ← ys.mapM fun y => `(bracketedBinder| {$y : _})
    let qsB ← qs.mapM fun q => `(bracketedBinder| {$q : Nat})
    let nMk := (pick taken #["leanMk_" ++ ctorLabel c] #[s!"leanMkIdx_{c.cidx}"])[0]!
    taken := taken.push nMk
    out := out.push { name := nm nMk, skip := none, mayFail := instMay c, deps := #[], cmd := (← `(
      /-- Construction: an object at `w` with the constructor's tag, object
      fields holding the arguments and a scalar area encoding them holds
      the constructor's value. -/
      theorem $(root nMk) $(base):bracketedBinder* {$Hh : LeanObjectModel.LeanHeap}
          {$w : Nat} {$hdr : LeanObjectModel.ObjHdr} $qsB:bracketedBinder* {$sc : List UInt8}
          $ysB:bracketedBinder* (hw : LeanObjectModel.IsObjPtr $w)
          (hH : $Hh $w = some ($hdr, .ctor [$qsT,*] $sc)) (ht : ($hdr).tag = $t) (ho : ($hdr).other = $n)
          (hsc : ($sc).length = $sz) $hyps:bracketedBinder* :
          LeanObjectModel.LeanRepr.boxed $Hh $ctorApp $w := $pf)) }
    -- The list of the representation's conjuncts (`leanConjs`) and their
    -- locality (`leanConjsLocal`), each proved once, for a constructor
    -- without a recursive field (whose locality is the instance being
    -- derived): `leanFrame` and each update lemma are then one step
    -- (`Conjs.frame`, `CtorObjAt.set_conjs`), for any number of fields.
    if helperSkip.isNone && !c.fields.any (· matches .object _ true) then
      let objs := mkIdent `objs
      let nConjs := (pick taken #[if isStruct then "leanConjs" else s!"leanConjs_{c.cidx}"]
        #[s!"leanConjsIdx_{c.cidx}"])[0]!
      taken := taken.push nConjs
      let nConjsLocal := (pick taken
        #[if isStruct then "leanConjsLocal" else s!"leanConjsLocal_{c.cidx}"]
        #[s!"leanConjsLocalIdx_{c.cidx}"])[0]!
      taken := taken.push nConjsLocal
      conjHelpers := conjHelpers.push (c.cidx, nConjs, nConjsLocal)
      let (pat, vars) ← ctorPattern indVal c
      let conj ← boxedConj (ref "leanBoxed") c vars Hh
      let mut entries : Array (TSyntax `term) := #[]
      let mut locPfs : Array (TSyntax `term) := #[]
      for i in [0:idx] do
        let some k := ci[i]! | continue
        let cj := conj[k]!
        match c.fields[i]! with
        | .object j _ =>
          entries := entries.push (← `((some $(quote j), fun ($Hh : LeanObjectModel.LeanHeap)
            ($objs : List Nat) ($sc : List UInt8) => $cj)))
          locPfs := locPfs.push (← `(LeanObjectModel.ConjLocal.obj _ _ rfl))
        | .scalar .. =>
          entries := entries.push (← `((none, fun ($Hh : LeanObjectModel.LeanHeap)
            ($objs : List Nat) ($sc : List UInt8) => $cj)))
          locPfs := locPfs.push (← `(LeanObjectModel.ConjLocal.scalar fun _ _ _ h => h))
        | .erased => pure ()
      let mut defAlts : Array (TSyntax ``Parser.Term.matchAlt) :=
        #[← `(Parser.Term.matchAltExpr| | $pat => [$entries,*])]
      if cs.size > 1 then
        defAlts := defAlts.push (← `(Parser.Term.matchAltExpr| | _ => []))
      -- (A structure's takes the value, for the update lemmas; an
      -- inductive's the constructor's arguments, so that it unfolds.)
      let (locB, locArg, locPf) ← if isStruct then
          pure (#[← `(bracketedBinder| ($sV : $tApp))], (⟨sV⟩ : TSyntax `term),
            ← `(match $sV:ident with | $pat => ⟨$locPfs,*, trivial⟩))
        else
          pure (← ys.mapM fun y => `(bracketedBinder| ($y : _)), ctorApp, ← `(⟨$locPfs,*, trivial⟩))
      out := out.push { name := nm nConjs, mayFail := instMay c, helper := true, cmd := (← `(
        /-- The conjuncts of the representation, with the object field each reads. -/
        private def $(root nConjs) $(base):bracketedBinder* :
            $tApp → List (Option Nat × LeanObjectModel.Conj)
          $defAlts:matchAlt*)) }
      let dConjs := #[nm nConjs]
      -- (Its parameters explicit, as its uses pass them: some constructor's
      -- arguments need not mention them.)
      let explicitPs ← (argNames.extract 0 indVal.numParams).mapM fun a =>
        `(bracketedBinder| ($(mkIdent a)))
      out := out.push { name := nm nConjsLocal, mayFail := instMay c, deps := dConjs, helper := true, cmd := (← `(
        /-- The conjuncts of the representation are local. -/
        private theorem $(root nConjsLocal) $(explicitPs ++ reprB ++ localB):bracketedBinder*
            $locB:bracketedBinder* :
            LeanObjectModel.AllLocal $n ($(root nConjs) $locArg) := $locPf)) }
    -- The in-place update of each object field of a structure: one step
    -- from the helpers, or, where they are not generated for a reason
    -- that leaves the update provable (a private instance in scope that
    -- they could pick up), a direct proof, which names every field (so
    -- their total size is quadratic).
    let viaConjs := conjHelpers.find? (·.1 == c.cidx)
    let oldSet := viaConjs.isNone && proofWhy.isNone && lw.isNone && mis.isSome &&
      !c.fields.any (· matches .object _ true)
    if isStruct && (viaConjs.isSome || oldSet) then
      let objs := mkIdent `objs
      let hcs : Array Ident := (List.range m).toArray.map fun k => mkIdent (Name.mkSimple s!"hc{k}")
      let projOk := projs.size == structFields.size && !projs.any isPrivateName
      for i in [0:idx] do
        let .object j _ := c.fields[i]! | continue
        let fname := mkIdent structFields[i]!
        let vV := mkIdent `v
        let qV := mkIdent `q
        let nSet := (pick taken #["leanSet_" ++ fieldLabel c i] #[s!"leanSetIdx_{i}"])[0]!
        taken := taken.push nSet
        -- The updated value: `{ s with f := v }`, or, for a structure with an
        -- instance parameter (which the structure instance would find again,
        -- possibly as another instance), the constructor applied to `v` and
        -- the other projections (not for private ones).
        let upd ← if instParam && projOk then
            `(@$(mkCIdent c.name) $params* $(← (List.range idx).toArray.mapM fun i' =>
                if i' == i then pure (⟨vV⟩ : TSyntax `term) else `(@$(mkCIdent projs[i']!) $params* $sV))*)
          else `(({ $sV with $fname:ident := $vV } : $tApp))
        let skipF := setSkip <|> (if c.dependedOn[i]! then
            some m!"another field's type depends on field {i + 1}" else none)
        -- (Stated with `{ s with … }`, which finds the instance again.)
        let mayF := instMay c <|> (if instParam && !projOk then
            some m!"`{T}` has an instance parameter and a private field" else none)
        let (dSet, pf) ← match viaConjs with
          | some (_, nConjs, nConjsLocal) =>
            pure (#[nm nConjs, nm nConjsLocal], ← `(term|
              LeanObjectModel.CtorObjAt.set_conjs (t := $t) (n := $n) (s := $sz) (j := $(quote j))
                ($(root nConjsLocal) $params* $sV) (LeanObjectModel.Uniq.sole hS hu hr).2 hs hH rfl hv hq))
          | none =>
            let mut pfs : Array (TSyntax `term) := #[]
            for i' in [0:idx] do
              let some k := ci[i']! | continue
              let proj : TSyntax `term := ⟨hcs[k]!⟩
              match c.fields[i']! with
              | .erased => pure ()
              | .object j' _ =>
                if j' == j then
                  pfs := pfs.push (← `(LeanObjectModel.CtorObjAt.set_self hno (by rw [hl]; decide) hq hv))
                else
                  pfs := pfs.push (← `(LeanObjectModel.CtorObjAt.set_other hno hp hH (by rw [hl]; decide)
                    (by decide) $proj))
              | .scalar .. => pfs := pfs.push proj
            let pf ← ctorProof (← `(hp)) hdr (← `(List.set $objs $(quote j) $qV)) sc
              (← `(LeanObjectModel.CtorObjAt.set_at)) (← `(ht)) (← `(ho)) (← `(by simp [hl])) (← `(hsl)) pfs
            let hcT : Array (TSyntax `term) := hcs.map (⟨·.raw⟩)
            let pf ← match hcs.size with
              | 0 => pure pf
              | 1 => `(have $(hcs[0]!):ident := hP; $pf)
              | _ => `(match hP with | ⟨$hcT,*⟩ => $pf)
            pure (#[], ← `(term| by
              have hno := (LeanObjectModel.Uniq.sole hS hu hr).2
              cases $sV:ident
              obtain ⟨hp, ht, ho, hl, hsl, hP⟩ :=
                LeanObjectModel.CtorObjAt.of_at (t := $t) (n := $n) (s := $sz) hs hH
              exact $pf))
        out := out.push { name := nm nSet, skip := skipF, mayFail := mayF, deps := dSet, cmd := (← `(
          /-- In-place update of an object field: replacing the field's word, in
          an object nothing else refers to (an exclusive object the caller
          holds a reference to, `Uniq.sole`), by a word `q` holding `v`
          other than `p` itself, gives the updated structure. -/
          theorem $(root nSet) $(base ++ localB):bracketedBinder*
              {$Hh : LeanObjectModel.LeanHeap} {ext : Nat → Nat} {$p $qV : Nat}
              {$hdr : LeanObjectModel.ObjHdr} {$objs : List Nat} {$sc : List UInt8} {$sV : $tApp} {$vV : _}
              (hS : LeanObjectModel.RCSound $Hh ext) (hu : LeanObjectModel.Uniq $Hh $p)
              (hr : LeanObjectModel.Ref ext $p) (hs : LeanObjectModel.LeanRepr.boxed $Hh $sV $p)
              (hH : $Hh $p = some ($hdr, .ctor $objs $sc))
              (hv : LeanObjectModel.LeanRepr.boxed $Hh $vV $qV) (hq : $qV ≠ $p) :
              LeanObjectModel.LeanRepr.boxed
                (LeanObjectModel.LeanHeap.set $Hh $p ($hdr, .ctor (List.set $objs $(quote j) $qV) $sc))
                $upd $p := $pf)) }
  -- The inversion, for more than one constructor: through the constructor
  -- index (`T.ctorIdx`, and each constructor's `C.elim`), which one
  -- lemma, `leanCtorWord`, reads from the word by a single match, so
  -- that each inversion is one step. Without those declarations
  -- (`set_option genCtorIdx false` where `T` was declared), each
  -- inversion matches on every constructor instead, so their total size
  -- is quadratic. An object constructor's tag byte is its index only
  -- below 256 (there is no inversion beyond).
  let objIdxOk := cs.all fun c => (c.size == 0 && c.scSize == 0) || c.cidx < 256
  let ctorIdxFn := T ++ `ctorIdx
  -- (Not through a private helper that could see another instance.)
  let viaIdx := env.contains ctorIdxFn && cs.all (fun c => env.contains (c.name ++ `elim)) &&
    mis.isNone
  if cs.size ≥ 2 && objIdxOk then
    let x := mkIdent `x
    let nWord ← if viaIdx then do
        let nWord := (pick taken #["leanCtorWord"] #["leanCtorWordIdx"])[0]!
        taken := taken.push nWord
        let ci ← `($(mkCIdent ctorIdxFn) $x)
        let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
        for c in cs do
          let mut args : Array (TSyntax `term) := #[]
          for _ in [0:indVal.numParams + c.fields.size] do args := args.push (← `(_))
          let pat ← `(@$(mkCIdent c.name) $args*)
          let body ← if c.size == 0 && c.scSize == 0 then
              `(LeanObjectModel.ValueAt.ctorWord_box (c := $(quote c.cidx)) (fun _ h => h) (by decide) h)
            else
              `(LeanObjectModel.ValueAt.ctorWord_obj (t := $(quote c.cidx)) (n := $(quote c.size))
                  (s := $(quote c.scSize)) (fun _ h => h) (by decide) h)
          alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat, h => $body))
        out := out.push { name := nm nWord, skip := viewSkip, mayFail := mis, helper := true, cmd := (← `(
          /-- The constructor index of the value a word holds: a nullary
          constructor's word is its box, an object's tag byte is its index. -/
          private theorem $(root nWord) $(base ++ vb):bracketedBinder* {$x : $tApp}
              ($h : LeanObjectModel.ValueAt $prof $view $p $x) :
              ($ci < 2 ^ 63 ∧ $p = LeanObjectModel.box $ci) ∨
                ($ci < 256 ∧ ¬ LeanObjectModel.IsScalar $p ∧ $view ($p + 7) = some (UInt8.ofNat $ci)) :=
            match $x:ident, $h:ident with $alts:matchAlt*)) }
        pure (some nWord)
      else pure none
    for c in cs do
      let idx := c.fields.size
      let ys : Array Ident := (List.range idx).toArray.map fun i => mkIdent (Name.mkSimple s!"y{i}")
      let ysT : Array (TSyntax `term) := ys.map (⟨·⟩)
      let concl ← ys.foldrM (fun y acc => `(∃ $y:ident, $acc))
        (← `($x = @$(mkCIdent c.name) $params* $ys*))
      let okBody ← if ys.isEmpty then `(rfl) else `(⟨$ysT,*, rfl⟩)
      let nullary := c.size == 0 && c.scSize == 0
      let hyps ← if nullary then
          pure #[← `(bracketedBinder| (hp : $p = LeanObjectModel.box $(quote c.cidx)))]
        else pure #[← `(bracketedBinder| (hs : ¬ LeanObjectModel.IsScalar $p)),
          ← `(bracketedBinder| (ht : $view ($p + 7) = some (UInt8.ofNat $(quote c.cidx))))]
      let pf ← match nWord with
        | some nWord =>
          let hidx ← if nullary then
              `(LeanObjectModel.ctorWord_eq_of_box ($(root nWord) $h) (by decide) hp)
            else `(LeanObjectModel.ctorWord_eq_of_obj ($(root nWord) $h) (by decide) hs ht)
          let k ← if ys.isEmpty then pure okBody else `(no_implicit_lambda% (fun $ys* => $okBody))
          `($(mkCIdent (c.name ++ `elim)) (motive := fun $x:ident => $concl) $x $hidx $k)
        | none => do
          let mut pargs : Array (TSyntax `term) := #[]
          for _ in [0:indVal.numParams] do pargs := pargs.push (← `(_))
          -- (Fresh binders: a `match_pattern` definition `y0` in scope is none.)
          let ysF : Array (TSyntax `term) ← (List.range idx).toArray.mapM fun i =>
            return ⟨mkIdent (← MonadQuotation.addMacroScope (Name.mkSimple s!"y{i}"))⟩
          let pat ← `(@$(mkCIdent c.name) $(pargs ++ ysF)*)
          let okBody ← if ysF.isEmpty then `(rfl) else `(⟨$ysF,*, rfl⟩)
          let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
          for c' in cs do
            let mut args : Array (TSyntax `term) := #[]
            for _ in [0:indVal.numParams + c'.fields.size] do args := args.push (← `(_))
            let pat' ← `(@$(mkCIdent c'.name) $args*)
            if c'.cidx == c.cidx then
              alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat, _ => $okBody))
            else
              let nullary' := c'.size == 0 && c'.scSize == 0
              let body ← match nullary, nullary' with
                | false, false =>
                  `((LeanObjectModel.ValueAt.ctor_tag_ne (t := $(quote c'.cidx)) (n := $(quote c'.size))
                      (s := $(quote c'.scSize)) (fun _ h => h) h ht (by decide)).elim)
                | false, true =>
                  `((hs ((LeanObjectModel.ValueAt.box_eq (c := $(quote c'.cidx)) (fun _ h => h) h) ▸
                      LeanObjectModel.box_isScalar $(quote c'.cidx))).elim)
                | true, false =>
                  `(((LeanObjectModel.ValueAt.ctor_not_scalar (t := $(quote c'.cidx)) (n := $(quote c'.size))
                      (s := $(quote c'.scSize)) (fun _ h => h) h) (hp ▸ LeanObjectModel.box_isScalar $(quote c.cidx))).elim)
                | true, true =>
                  `(absurd (LeanObjectModel.box_injective (by decide) (by decide)
                      (hp.symm.trans (LeanObjectModel.ValueAt.box_eq (c := $(quote c'.cidx)) (fun _ h => h) h)))
                      (by decide))
              alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat', h => $body))
          `(match $x:ident, $h:ident with $alts:matchAlt*)
      let nInv := (pick taken #["leanInv_" ++ ctorLabel c] #[s!"leanInvIdx_{c.cidx}"])[0]!
      taken := taken.push nInv
      out := out.push { name := nm nInv, skip := viewSkip, mayFail := mis, deps := nWord.toArray.map nm, cmd := (← `(
        /-- Inversion: the word read, and for an object its tag byte, give the constructor. -/
        theorem $(root nInv) $(base ++ vb):bracketedBinder* {$x : $tApp}
            ($h : LeanObjectModel.ValueAt $prof $view $p $x) $hyps:bracketedBinder* : $concl := $pf)) }
  -- Locality, by recursion on the value.
  let H := mkIdent `H
  let H' := mkIdent `H'
  let w := mkIdent `w
  let nFrame := (pick taken #["leanFrame"] #["leanFrameIdx"])[0]!
  taken := taken.push nFrame
  let frameRef := ref nFrame
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for c in cs do
    let (pat, vars) ← ctorPattern indVal c
    if c.size == 0 && c.scSize == 0 then
      alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat, _, _, h => h))
      continue
    if let some (_, _, nCL) := conjHelpers.find? (·.1 == c.cidx) then
      let ys : Array (TSyntax `term) ← (List.range c.fields.size).toArray.mapM fun i =>
        return ⟨mkIdent (← MonadQuotation.addMacroScope (Name.mkSimple s!"y{i}"))⟩
      let mut pargs : Array (TSyntax `term) := #[]
      for _ in [0:indVal.numParams] do pargs := pargs.push (← `(_))
      let pat ← `(@$(mkCIdent c.name) $(pargs ++ ys)*)
      -- (The parameters passed: a constructor's arguments need not mention
      -- them. The instances, the section's included, are found.)
      let arg ← if isStruct then `(($(root nCL) $params* $pat))
        else `(($(root nCL) $params* $ys*))
      alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat, _, hag, h =>
        LeanObjectModel.CtorObjAt.frame (t := $(quote c.cidx)) (n := $(quote c.size))
          (s := $(quote c.scSize)) hag h fun _ sc _ hfr hP => LeanObjectModel.Conjs.frame (sc := sc) $arg hfr hP))
      continue
    let (ci, m) := conjIdx c
    let mut pfs : Array (TSyntax `term) := #[]
    for i in [0:c.fields.size] do
      let some k := ci[i]! | continue
      let proj ← conjProj (← `(hP)) k m
      match c.fields[i]! with
      | .erased => pure ()
      | .object j false =>
        pfs := pfs.push (← `(LeanObjectModel.LeanRepr.Local.frame (hfr $(quote j) (by decide)) $proj))
      | .object j true =>
        pfs := pfs.push (← `($frameRef $(vars[i]!) _ (hfr $(quote j) (by decide)) $proj))
      | .scalar .. => pfs := pfs.push proj
    -- One conjunct is the proof itself (it may be an equation, which `⟨_⟩`
    -- would take apart).
    let pf ← match pfs.size with
      | 0 => `(trivial)
      | 1 => pure pfs[0]!
      | _ => `(⟨$pfs,*⟩)
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat, _, hag, h =>
      LeanObjectModel.CtorObjAt.frame (t := $(quote c.cidx)) (n := $(quote c.size))
        (s := $(quote c.scSize)) hag h fun _ _ _ hfr hP => $pf))
  let dFrame := conjHelpers.flatMap fun (_, a, b) => #[nm a, nm b]
  out := out.push { name := nm nFrame, skip := frameSkip, mayFail := anyInst, deps := dFrame, cmd := (← `(
    /-- The representation reads only the shapes of its footprint. -/
    theorem $(root nFrame) $(base ++ localB):bracketedBinder* {$H $H' : LeanObjectModel.LeanHeap} :
        ∀ (x : $tApp) ($w : Nat), (∀ a, LeanObjectModel.Footprint $H $w a → LeanObjectModel.SameShape $H $H' a) →
          LeanObjectModel.LeanRepr.boxed $H x $w → LeanObjectModel.LeanRepr.boxed $H' x $w
      $alts:matchAlt*)) }
  let nLocal := (pick taken #["leanLocal"] #["leanLocalIdx"])[0]!
  if localOn then
    let dLocal := #[nm nFrame]
    out := out.push { name := nm nLocal, skip := frameSkip, mayFail := anyInst, deps := dLocal, framed := true, cmd := (← `(
      instance $(root nLocal):ident $(base ++ localB):bracketedBinder* :
          LeanObjectModel.LeanRepr.Local $tApp :=
        ⟨fun hag h => $(root nFrame) _ _ hag h⟩)) }
  return out

/-- The `LeanRepr.Local` instance's name for a wrapper or an enumeration:
`leanLocal`, or `leanLocalIdx` (with `'`s) if that is taken. -/
def localName (T : Name) : TermElabM String := do
  let env ← getEnv
  let taken (n : String) := env.contains (T ++ Name.mkSimple n) ||
    env.contains (mkPrivateName env (T ++ Name.mkSimple n))
  if !taken "leanLocal" then return "leanLocal"
  let mut n := "leanLocalIdx"
  for _ in [0:64] do
    if !taken n then break
    n := n ++ "'"
  return n

register_option deriving.leanRepr.local : Bool := {
  defValue := true
  descr := "whether `deriving LeanRepr` adds the `LeanRepr.Local` instance (`T.leanLocal`) \
    when its proof elaborates; the lemmas are generated either way, and so is `T.leanFrame` \
    (the instance's proof) for a type of constructor objects (a wrapper's or an \
    enumeration's proof is inline in the instance)"
}

register_option deriving.leanRepr.lemmas : Bool := {
  defValue := true
  descr := "whether `deriving LeanRepr` generates its lemmas and the `LeanRepr.Local` instance \
    (off: only the definitions and the `LeanRepr` and `LeanReprDec` instances, as before \
    the lemmas existed, for a module that declares its own with the same names)"
}

register_option deriving.leanRepr.lemmas.lenient : Bool := {
  defValue := false
  descr := "whether `deriving LeanRepr` skips, without an error, a generated lemma (or the \
    `LeanRepr.Local` instance) that does not elaborate; off, that is an error naming the \
    type and the lemma (the lemmas not generated by design, listed in the handler's \
    documentation, are skipped either way)"
}

/-- The commands for one inductive type: the required ones (the
definitions and instances), and the preparation of the lemmas and the
`LeanRepr.Local` instance, each with when it is not generated. -/
def mkCmds (T : Name) : CommandElabM (Array Command × TermElabM (Array OptCmd)) := do
  let localOn := deriving.leanRepr.local.get (← getOptions)
  let lemmasOn := deriving.leanRepr.lemmas.get (← getOptions)
  let isPublic := (← getScope).isPublic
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
    -- (The optional commands are prepared only after the required ones
    -- elaborate, by `mkOpt`, so their preparation cannot block them.)
    let localB : TermElabM _ := localBinders indVal argNames used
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
      let mkOpt : TermElabM (Array OptCmd) := do
        if !localOn then return #[]
        let skip ← match ← notVisible isPublic [``LeanObjectModel.LeanRepr.Local] with
          | some why => pure (some why)
          | none => inCtor indVal c.name used fun _ fs withLoc => do
            let ty ← instantiateMVars (← inferType fs[info.fieldIdx]!)
            if ← hasLocal ty withLoc then return none
            return some m!"the field's type has no `LeanRepr.Local` instance:{indentD (← ppExpr ty)}"
        let localB ← localB
        let n ← localName T
        let mayFail : Option MessageData :=
          if c.instField then some m!"`{c.name}` has an instance-implicit field" else none
        let mayFail := mayFail <|> (← instMismatch indVal cs used isPublic)
        return #[{ name := T ++ Name.mkSimple n, skip, mayFail, cmd := (←
          `(instance $(root n):ident $(implicits ++ reprB ++ localB):bracketedBinder* :
            LeanObjectModel.LeanRepr.Local $tApp :=
          ⟨fun {_ _ x _} hag h => match x, h with
            | $pat, h => LeanObjectModel.LeanRepr.Local.frame (x := $f) hag h⟩)) }]
      return (#[inst, dec], if lemmasOn then mkOpt else pure #[])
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
      let mkOpt : TermElabM (Array OptCmd) := do
        if !localOn then return #[]
        let n ← localName T
        let skip ← notVisible isPublic [``LeanObjectModel.LeanRepr.Local]
        return #[{ name := T ++ Name.mkSimple n, skip, cmd := (←
          `(instance $(root n):ident $(implicits ++ reprB):bracketedBinder* :
            LeanObjectModel.LeanRepr.Local $tApp :=
          ⟨fun _ h => h⟩)) }]
      return (#[cidxDef, inst, dec], if lemmasOn then mkOpt else pure #[])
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
      let mut decBody ← decBodyOf boxedFn c vars H body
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
    let mkOpt : TermElabM (Array OptCmd) :=
      do lemmaCmds indVal cs argNames implicits reprB (← localB) tApp localOn used isPublic
    return (#[boxedDef, domDef, decDef, inst, dec], if lemmasOn then mkOpt else pure #[])

/-- The handler: one set of definitions per type, exposed (in a module) so
that importers can unfold the layout statements. -/

def handlerCore (typeNames : Array Name) : CommandElabM Bool := do
  withScope (fun sc => { sc with
      attrs := Unhygienic.run `(Parser.Term.attrInstance| expose) :: sc.attrs }) do
    for T in typeNames do
      let (req, mkOpt) ← mkCmds T
      let errors : CommandElabM Nat := do
        return (← get).messages.toList.filter (·.severity == .error) |>.length
      for cmd in req do
        trace[Elab.Deriving.leanRepr] "{cmd}"
        let before ← errors
        elabCommand cmd
        -- Stop at the first failing definition (a field type without a
        -- `LeanRepr` instance, say) rather than repeating its error.
        if (← errors) > before then
          return
      -- The lemmas and the `LeanRepr.Local` instance. Those not generated
      -- by design (`OptCmd.skip`, the module documentation's list) are not
      -- elaborated; any other that does not elaborate is an error naming
      -- it, unless it is one that may not (`OptCmd.mayFail`) or
      -- `deriving.leanRepr.lemmas.lenient` is on: then it is dropped, with
      -- its errors. A failure of their preparation is an error too.
      let lenient := deriving.leanRepr.lemmas.lenient.get (← getOptions)
      let hint := m!"\nThis is a bug in the `deriving LeanRepr` handler. \
        `set_option deriving.leanRepr.lemmas.lenient true` skips the lemmas that do not \
        elaborate; `set_option deriving.leanRepr.lemmas false` generates none."
      -- (`try … finally` with a flag, so that the state is restored on every
      -- exit but success: `catch` does not see interrupts.)
      let opt ← do
        let saved ← get
        let ok ← IO.mkRef false
        try
          let fail (ex : Exception) : CommandElabM (Array OptCmd) := do
            if ex.isInterrupt then throw ex
            unless lenient do
              logError m!"deriving LeanRepr: preparing the lemmas for `{T}` failed:{indentD ex.toMessageData}{hint}"
            pure #[]
          -- (In the section's context, with its variables, as the generated
          -- proofs see them.)
          let r ← try runTermElabM fun _ => tryCatchRuntimeEx mkOpt fun ex =>
              if ex.isInterrupt then throw ex else throw ex
            catch ex => fail ex
          ok.set true
          pure r
        finally
          unless (← ok.get) do set saved
      let mut absent : Array Name := #[]
      for o in opt do
        if let some why := o.skip then
          trace[Elab.Deriving.leanRepr] "(not generated: {why}) {o.name}"
          absent := absent.push o.name
          continue
        -- (`leanLocal` passes `leanFrame` no `include`d variable, which is
        -- found only if it is an instance.)
        let mayFail := o.mayFail <|> if o.framed && !(← getScope).includedVars.isEmpty then
          some m!"the section has `include`d variables" else none
        if let some d := o.deps.find? absent.contains then
          trace[Elab.Deriving.leanRepr] "(not generated: `{d}` is not) {o.name}"
          absent := absent.push o.name
          continue
        trace[Elab.Deriving.leanRepr] "{o.cmd}"
        let saved ← get
        modify fun st => { st with messages := {} }
        -- Synchronously, so that a failing proof's errors are in the log
        -- before the check (asynchronous proofs report theirs later). On
        -- any exception (an interrupt), the state, log included, is restored
        -- before it propagates.
        let ok ← IO.mkRef false
        try
          withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
          -- (A lemma takes the section's variables as any theorem would,
          -- `include`d and instance ones it does not use included, without
          -- the linter's warning; a private helper, which its uses apply
          -- positionally, no `include`d one.)
          withScope (fun sc =>
              { sc with includedVars := if o.helper then [] else sc.includedVars,
                        opts := sc.opts.setBool `linter.unusedSectionVars false }) do
            elabCommand o.cmd
          ok.set true
        finally
          unless (← ok.get) do set saved
        if (← get).messages.hasErrors then
          let errs := (← get).messages.toList.filter (·.severity == .error)
          set saved
          absent := absent.push o.name
          if let some why := mayFail then
            trace[Elab.Deriving.leanRepr] "(dropped: {why}) {o.name}"
          else if lenient then
            trace[Elab.Deriving.leanRepr] "(dropped, lenient) {o.name}"
          else
            let msgs := MessageData.joinSep (errs.map (indentD ·.data)) "\n"
            logError m!"deriving LeanRepr: the generated `{o.name}` for `{T}` does not \
              elaborate:\n{msgs}{hint}"
        else
          modify fun st => { st with messages := saved.messages ++ st.messages }
  return true

/-- The recursion depth and heartbeats the generated declarations get: the
defaults (or the current values, if larger), scaled with the number of
constructors and of fields of the largest one, since some proofs (a
construction's, the locality proof's match) grow with them. -/
def limits (typeNames : Array Name) (rd hb : Nat) : CoreM (Nat × Nat) := do
  let mut (k, m) := (0, 0)
  for T in typeNames do
    if let some (.inductInfo iv) := (← getEnv).find? T then
      k := max k iv.ctors.length
      for c in iv.ctors do
        if let some (.ctorInfo ci) := (← getEnv).find? c then m := max m ci.numFields
  return (if rd == 0 then 0 else max rd (512 + 8 * m),
    if hb == 0 then 0 else hb * (1 + (k + m) / 128))

@[inherit_doc handlerCore]
def handler (typeNames : Array Name) : CommandElabM Bool := do
  let rd := (← get).maxRecDepth
  let hb := maxHeartbeats.get (← getOptions)
  let (rd', hb') ← liftCoreM (limits typeNames rd hb)
  modify fun s => { s with maxRecDepth := rd' }
  try
    withScope (fun sc => { sc with opts := maxRecDepth.set (maxHeartbeats.set sc.opts hb') rd' }) do
      handlerCore typeNames
  finally
    modify fun s => { s with maxRecDepth := rd }

initialize
  registerDerivingHandler ``LeanObjectModel.LeanRepr handler
  registerTraceClass `Elab.Deriving.leanRepr

end LeanObjectModel.Derive
