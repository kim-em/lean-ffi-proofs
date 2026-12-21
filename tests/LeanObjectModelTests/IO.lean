/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import LeanObjectModel

/-!
# `BaseIO`, `EIO` and `IO` at an `@[export]` boundary

The compiler agrees with `LeanObjectModel.Repr.IO`: for real `@[export]`
declarations of this module,
- the IR has the world as a `void` parameter, and the C `EmitC` emits for
  them (the declaration lines of this module's C, generated here) has no
  world parameter, and returns the result type's C type: the value's
  own for `BaseIO`, a `lean_object *` for `EIO` and `IO`;
- `ST.Out` is a trivial structure over `val`, and `EST.Out.ok` and
  `EST.Out.error` have tags 0 and 1, one object field and a `void` one,
  and no scalar area (the compiler's persisted layouts).

`@[extern]` declarations cannot be added here: the source audit forbids
them in this repository; a call of `Init`'s `IO.initializing` is checked
instead. `EmitC` declares them through the same
`emitFnDeclAux` as exports, which drops the `void` parameters
(`Lean/Compiler/LCNF/EmitC.lean` 460-525 at v4.38.0-rc1); a probe outside
the repository showed `size_t f(size_t)` for `USize → BaseIO USize`.

Then, on concrete heaps: the results represent what they should and not
what they should not, and each predicate is satisfiable in an encoded
heap. The runtime fixtures (`scripts/fixtures.sh`) check the same
predicates against objects built by compiled code.
-/

namespace LeanObjectModelIOTests

open LeanObjectModel

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

@[export lom_io_base_usize] def baseUSize (x : USize) : BaseIO USize := pure (x + 1)
@[export lom_io_base_u64] def baseU64 (x : UInt64) : BaseIO UInt64 := pure (x * 3)
@[export lom_io_base_bool] def baseBool (x : Nat) : BaseIO Bool := pure (x == 3)
@[export lom_io_base_float] def baseFloat (x : Nat) : BaseIO Float := pure x.toFloat
@[export lom_io_base_nat] def baseNat (x : Nat) : BaseIO Nat := pure (x + 1)
@[export lom_io_base_noarg] def baseNoArg : BaseIO Nat := pure 7
@[export lom_io_io_nat] def ioNat (x : Nat) : IO Nat :=
  if x == 0 then throw (.userError "zero") else pure (x + 1)
@[export lom_io_io_u64] def ioU64 (x : UInt64) : IO UInt64 :=
  if x == 0 then throw (.userError "zero") else pure (x + 1)
@[export lom_io_io_noarg] def ioNoArg : IO Unit := pure ()
@[export lom_io_eio_str] def eioStr (x : Nat) : EIO String Nat :=
  if x == 0 then throw "zero" else pure (x * 2)
@[export lom_io_borrow] def ioBorrow (x : USize) (s : String) : IO UInt8 :=
  pure (x.toUInt8 + s.length.toUInt8)
-- An irrelevant parameter: an `@[export]` keeps a `lean_object *` slot for
-- it (`Own.erased`; Lean's own calls go through a `___redArg` helper
-- without it, out of scope).
@[export lom_io_base_erased] def baseErased (x : UInt64) (_h : True) : BaseIO UInt64 := pure x
@[export lom_io_base_u64_noarg] def baseU64NoArg : BaseIO UInt64 := pure 5

/-- A call of a standard named extern of `Init` (`IO.initializing`,
`lean_io_initializing`, a nullary `BaseIO Bool`): `EmitC`'s call path
(`emitFap`). -/
@[export lom_io_calls] def calls (x : UInt64) : BaseIO UInt64 := do
  let b ← IO.initializing
  pure (if b then x else x + 1)

open Lean Compiler.LCNF in
run_meta do
  -- The IR: the declared parameters, then the world as `void`.
  let ir (n : Name) (ps : Array IR.IRType) (r : IR.IRType) : MetaM Unit := do
    let some d := IR.findEnvDecl (← getEnv) n | throwError "no IR for {n}"
    unless d.params.map (·.ty) == ps && d.resultType == r do
      throwError "{n}: {d.params.map (·.ty)} → {d.resultType}"
  ir ``baseUSize #[.usize, .void] .usize
  ir ``baseU64 #[.uint64, .void] .uint64
  ir ``baseBool #[.tobject, .void] .uint8
  ir ``baseFloat #[.tobject, .void] .float
  ir ``baseNat #[.tobject, .void] .tobject
  ir ``baseNoArg #[.void] .tobject
  ir ``ioNat #[.tobject, .void] .object
  ir ``ioU64 #[.uint64, .void] .object
  ir ``ioNoArg #[.void] .object
  ir ``eioStr #[.tobject, .void] .object
  ir ``ioBorrow #[.usize, .object, .void] .object
  ir ``baseErased #[.uint64, .erased, .void] .uint64
  ir ``baseU64NoArg #[.void] .uint64
  -- The C: no world parameter anywhere.
  let lines := (← emitC (← getMainModule)).splitOn "\n"
  for d in ["LEAN_EXPORT size_t lom_io_base_usize(size_t);",
      "LEAN_EXPORT uint64_t lom_io_base_u64(uint64_t);",
      "LEAN_EXPORT uint8_t lom_io_base_bool(lean_object*);",
      "LEAN_EXPORT double lom_io_base_float(lean_object*);",
      "LEAN_EXPORT lean_object* lom_io_base_nat(lean_object*);",
      "LEAN_EXPORT lean_object* lom_io_base_noarg();",
      "LEAN_EXPORT lean_object* lom_io_io_nat(lean_object*);",
      "LEAN_EXPORT lean_object* lom_io_io_u64(uint64_t);",
      "LEAN_EXPORT lean_object* lom_io_io_noarg();",
      "LEAN_EXPORT lean_object* lom_io_eio_str(lean_object*);",
      "LEAN_EXPORT lean_object* lom_io_borrow(size_t, lean_object*);",
      "LEAN_EXPORT uint64_t lom_io_base_erased(uint64_t, lean_object*);",
      "LEAN_EXPORT uint64_t lom_io_base_u64_noarg();"] do
    unless lines.contains d do
      throwError "the emitted C does not declare `{d}`; its declarations of lom_io_*: \
        {lines.filter fun l => (l.splitOn "lom_io_").length > 1 && l.endsWith ";" &&
          (l.splitOn " = ").length == 1}"
    -- And defined with the same parameter types (in C, the declaration
    -- `f()` does not fix the parameter count; the definition does).
    let name := (d.splitOn "(")[0]!
    -- the only declaration of the symbol
    let sym := (name.splitOn " ").getLast! ++ "("
    let ds := lines.filter fun l =>
      (l.splitOn sym).length > 1 && l.endsWith ";" && (l.splitOn " = ").length == 1
    unless ds == [d] do throwError "{sym}: declared as {ds}"
    let defs := lines.filter fun l => l.startsWith (name ++ "(") && l.endsWith "){"
    let sigOf (l : String) : String :=
      match l.splitOn "(" with
      | [head, rest] =>
        let ps := (rest.splitOn ")")[0]!
        let tys := if ps.isEmpty then [] else (ps.splitOn ", ").map fun p =>
          " ".intercalate (p.splitOn " ").dropLast
        head ++ "(" ++ ", ".intercalate tys ++ ");"
      | _ => l
    unless defs.map sigOf == [d] do
      throwError "`{d}` is defined as {defs}"
  -- The call: no argument, no world.
  let some body := (← emitC (← getMainModule)).splitOn "lom_io_calls(uint64_t v_" |>.drop 1 |>.head?
    | throwError "no definition of lom_io_calls"
  let body := (body.splitOn "\n}\n")[0]!
  for c in ["= lean_io_initializing();"] do
    unless (body.splitOn c).length > 1 do throwError "lom_io_calls does not contain `{c}`:{body}"
  unless lines.contains "uint8_t lean_io_initializing();" ||
      lines.contains "LEAN_EXPORT uint8_t lean_io_initializing();" do
    throwError "lean_io_initializing is not declared as `uint8_t lean_io_initializing()`: \
      {lines.filter fun l => (l.splitOn "lean_io_initializing").length > 1}"
  -- The layouts.
  let some info ← hasTrivialImpureStructure? ``ST.Out | throwError "ST.Out is not trivial"
  unless info.fieldIdx == 0 do throwError "ST.Out is represented as field {info.fieldIdx}"
  if (← hasTrivialImpureStructure? ``EST.Out).isSome then throwError "EST.Out is trivial"
  for (c, tag) in [(``EST.Out.ok, 0), (``EST.Out.error, 1)] do
    let l ← getCtorLayout c
    unless l.ctorInfo.cidx == tag && l.ctorInfo.size == 1 && l.ctorInfo.usize == 0 &&
        l.ctorInfo.ssize == 0 do
      throwError "{c}: cidx {l.ctorInfo.cidx}, {l.ctorInfo.size} object fields, \
        usize {l.ctorInfo.usize}, ssize {l.ctorInfo.ssize}"
    unless l.fieldInfo.size == 2 && l.fieldInfo[0]! matches .object 0 _ &&
        l.fieldInfo[1]! matches .void do
      throwError "{c}: the fields are not an object and a void"

/-! ## The definitions, read -/

-- A `BaseIO USize` result is a `size_t`, a `BaseIO Nat` one a `lean_object *`.
example (H : LeanHeap) (x : USize) (v : AbiVal) :
    BaseIOResult H x v ↔ v = .u64 (UInt64.ofNat x.toNat) := Iff.rfl
example (H : LeanHeap) (n : Nat) (v : AbiVal) :
    BaseIOResult H n v ↔ ∃ w, v = .obj w ∧ IsNat H w n := Iff.rfl
-- As a field, `ST.Out` is its value's boxed form.
example (H : LeanHeap) (s : ST.Internal.Void IO.RealWorld) (x : UInt64) (w : Nat) :
    LeanRepr.boxed H (ST.Out.mk x s) w ↔ BoxedBytes H w (leBytes 8 x.toNat) := Iff.rfl

/-! ## Concrete heaps -/

/-- `ok 5` at `0x40`; `error "e"` at `0x80`, the string at `0xc0`; a
boxed `UInt64` 9 at `0x100` and `ok` of it at `0x140`. -/
def heap : List (Nat × Obj) :=
  [(0x40, (⟨1, 16, 1, 0⟩, .ctor [box 5] [])),
   (0x80, (⟨1, 16, 1, 1⟩, .ctor [0xc0] [])),
   (0xc0, (⟨1, 0, 0, Layout.tagString⟩, .string 2 1 [101])),
   (0x100, (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 9))),
   (0x140, (⟨1, 16, 1, 0⟩, .ctor [0x100] []))]

abbrev H : LeanHeap := .ofList heap

example : EIOResult H (.ok 5 : Except String Nat) (.obj 0x40) := by decide
example : IOResultOk H (5 : Nat) (.obj 0x40) := by decide
example : EIOResult H (.error "e" : Except String Nat) (.obj 0x80) := by decide
example : IOResultError H (.obj 0x80) := by decide
example : IOResultOk H (9 : UInt64) (.obj 0x140) := by decide
example (s : ST.Internal.Void IO.RealWorld) :
    LeanRepr.repr H (EST.Out.ok (ε := String) (σ := IO.RealWorld) (5 : Nat) s) (.obj 0x40) :=
  (eioResult_ok_iff_out s).mp (by decide)
-- not a different value, not the other constructor, not an `Except`
example : ¬ EIOResult H (.ok 6 : Except String Nat) (.obj 0x40) := by decide
example : ¬ EIOResult H (.error "f" : Except String Nat) (.obj 0x80) := by decide
example : ¬ EIOResult H (.error "e" : Except String Nat) (.obj 0x40) := by decide
example : ¬ IOResultError H (.obj 0x40) := by decide
example : ¬ IOResultOk H (8 : UInt64) (.obj 0x140) := by decide
example : ¬ LeanRepr.repr H (Except.ok 5 : Except String Nat) (.obj 0x40) := by decide
example : ¬ LeanRepr.repr H (Except.error "e" : Except String Nat) (.obj 0x80) := by decide
-- the box is the value, not its result object
example : ¬ IOResultOk H (9 : UInt64) (.obj 0x100) := by decide
example : ¬ BaseIOResult H (9 : UInt64) (.obj 0x140) := by decide
example : BaseIOResult H (9 : UInt64) (.u64 9) := by decide

/-- Non-vacuity: the heap is encoded by some reader. -/
theorem heap_encoded : ∃ rd, Encodes A H rd := (encodes_ofList_exists (A := A) (by decide)).mpr (by decide)

theorem nonvacuous :
    (∃ rd, Encodes A H rd) ∧ EIOResult H (.ok 5 : Except String Nat) (.obj 0x40) ∧
      EIOResult H (.error "e" : Except String Nat) (.obj 0x80) ∧
      IOResultOk H (9 : UInt64) (.obj 0x140) :=
  ⟨heap_encoded, by decide, by decide, by decide⟩

end LeanObjectModelIOTests
