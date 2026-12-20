/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelDerive
import LeanObjectModel.Repr.IO

/-!
# nerodia's pointer wrappers are plain `usize`

nerodia (leanprover/nerodia) passes C pointers to and from CPython as
nested single-field structures over `USize`, some with `Prop` fields and
an instance-implicit `Prop` class field. Its C code treats each as a bare
`size_t`. These are copies of those structures (from `Nerodia/Data/Addr.lean`,
`Nerodia/Data/CPtr.lean` and `Nerodia/Control/CPyIO/Basic.lean`, at
toolchain v4.37.1), with two changes: the constructors nerodia declares
`private` (`NullableAddr.ofUSizeUnsafe`, `CPyBaseResult.ofCPtrUnsafe`,
`CPyResult.ofNullableCPtrUnsafe`) are public here, since `deriving
LeanRepr` does not accept private constructors, and `IsPy` has one
constructor instead of nerodia's two (over its own `Py` types).

The checks:
- `deriving LeanRepr` accepts each, and each derived `repr` is that of
  the inner `USize`, `.u64` of its value (by `rfl`). `CPyBaseResult α`
  and `CPyResult α` take `[LeanRepr α]`, though `α` is phantom: the
  handler asks for an instance for each parameter that a relevant
  field's type mentions (here `CPtr α`, `NullableCPtr α`), and
  nerodia's `α` is `Py T`, which has none;
- the compiler agrees: in the IR, each is a `usize` parameter and a
  `usize` result, and a function taking all six has six `usize`
  parameters.

The `BaseIO α` convention at an `@[export]` boundary (the C function
takes no world argument and returns `α`'s value directly; `IO α` returns
a result object instead) is `LeanObjectModel.Repr.IO`'s `BaseIOResult`:
for `BaseIO Addr`, the inner `USize`'s `.u64`. The IR check below and
`tests/LeanObjectModelTests/IO.lean` (which also checks the emitted C
signatures) show the compiler agrees.
-/

namespace LeanObjectModelNerodiaTests

open LeanObjectModel

universe u

structure NullableAddr where
  ofUSizeUnsafe ::
    toUSize : USize

def NullableAddr.null : NullableAddr := ⟨0⟩

def NullableAddr.IsNull (self : NullableAddr) : Prop := self = .null

structure Addr extends NullableAddr where
  ofNullableAddr ::
    not_isNull : ¬ toNullableAddr.IsNull

structure NullableCPtr (α : Type u) : Type where
  ofNullableAddrUnsafe ::
    nullableAddr : NullableAddr
    nonempty_of_not_isNull_nullableAddr (h : ¬ nullableAddr.IsNull) : Nonempty α

abbrev NullableCPtr.IsNull {α : Type u} (self : NullableCPtr α) : Prop :=
  self.nullableAddr.IsNull

structure CPtr (α : Type u) extends NullableCPtr α where
  ofNullableCPtr ::
    not_isNull : ¬ toNullableCPtr.IsNull

/-- A `Prop` class standing for nerodia's `IsPy`. -/
class inductive IsPy : (α : Type) → Prop
  | of_raw : IsPy Unit

structure CPyBaseResult (α : Type) extends toCPtrUnsafe : CPtr α where
  ofCPtrUnsafe ::
    [isPy : IsPy α]

structure CPyResult (α : Type) extends toNullableCPtrUnsafe : NullableCPtr α where
  ofNullableCPtrUnsafe ::
    isPy_of_not_isNull : ¬ toNullableCPtrUnsafe.IsNull → IsPy α

deriving instance LeanRepr for NullableAddr, Addr, NullableCPtr, CPtr, CPyBaseResult, CPyResult

/-! ## The derived representations are the inner `USize`'s -/

example (H : LeanHeap) (a : NullableAddr) (v : AbiVal) :
    LeanRepr.repr H a v ↔ v = .u64 (UInt64.ofNat a.toUSize.toNat) := Iff.rfl

example (H : LeanHeap) (a : Addr) (v : AbiVal) :
    LeanRepr.repr H a v ↔ v = .u64 (UInt64.ofNat a.toUSize.toNat) := Iff.rfl

example (H : LeanHeap) {α : Type} (a : NullableCPtr α) (v : AbiVal) :
    LeanRepr.repr H a v ↔ v = .u64 (UInt64.ofNat a.nullableAddr.toUSize.toNat) := Iff.rfl

example (H : LeanHeap) {α : Type} (a : CPtr α) (v : AbiVal) :
    LeanRepr.repr H a v ↔ v = .u64 (UInt64.ofNat a.nullableAddr.toUSize.toNat) := Iff.rfl

example (H : LeanHeap) {α : Type} [LeanRepr α] (a : CPyBaseResult α) (v : AbiVal) :
    LeanRepr.repr H a v ↔ v = .u64 (UInt64.ofNat a.nullableAddr.toUSize.toNat) := Iff.rfl

example (H : LeanHeap) {α : Type} [LeanRepr α] (a : CPyResult α) (v : AbiVal) :
    LeanRepr.repr H a v ↔ v = .u64 (UInt64.ofNat a.nullableAddr.toUSize.toNat) := Iff.rfl

/-- As a field word, each is the boxed `USize`. -/
example (H : LeanHeap) {α : Type} [LeanRepr α] (a : CPyBaseResult α) (w : Nat) :
    LeanRepr.boxed H a w ↔ LeanRepr.boxed H a.nullableAddr.toUSize w := Iff.rfl

/-- A `BaseIO Addr` entry point returns the inner `USize`, as a `size_t`. -/
example (H : LeanHeap) (a : Addr) (v : AbiVal) :
    BaseIOResult H a v ↔ v = .u64 (UInt64.ofNat a.toUSize.toNat) := Iff.rfl

/-! ## The compiler agrees -/

/-- Each wrapper as a parameter and as the result. -/
def idNullableAddr (a : NullableAddr) : NullableAddr := a
def idAddr (a : Addr) : Addr := a
def idNullableCPtr (a : NullableCPtr Nat) : NullableCPtr Nat := a
def idCPtr (a : CPtr Nat) : CPtr Nat := a
def idCPyBaseResult (a : CPyBaseResult Unit) : CPyBaseResult Unit := a
def idCPyResult (a : CPyResult Unit) : CPyResult Unit := a

/-- All six as parameters of one function. -/
def idAll (a : NullableAddr) (b : Addr) (c : NullableCPtr Nat) (d : CPtr Nat)
    (e : CPyBaseResult Unit) (f : CPyResult Unit) : CPyBaseResult Unit :=
  if a.toUSize = b.toUSize && c.nullableAddr.toUSize = d.nullableAddr.toUSize &&
    f.nullableAddr.toUSize = 0 then e else e

@[export lean_object_model_nerodia_io] def ioAddr (x : Addr) : BaseIO Addr := pure x

open Lean in
run_meta do
  let check (n : Name) (ps : Array IR.IRType) : MetaM Unit := do
    let some d := IR.findEnvDecl (← getEnv) n | throwError "no IR for {n}"
    unless d.params.map (·.ty) == ps && d.resultType == .usize do
      throwError "{n}: {d.params.map (·.ty)} → {d.resultType}"
  for n in [``idNullableAddr, ``idAddr, ``idNullableCPtr, ``idCPtr, ``idCPyBaseResult,
      ``idCPyResult] do
    check n #[.usize]
  check ``idAll #[.usize, .usize, .usize, .usize, .usize, .usize]
  -- `BaseIO Addr`: a `usize` and the erased world in the IR (the C
  -- signature drops the world: `size_t f(size_t)`), and a `usize` result.
  check ``ioAddr #[.usize, .void]

end LeanObjectModelNerodiaTests
