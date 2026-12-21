/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelTests.DeriveTypes

/-!
# The per-type lemmas `deriving LeanRepr` generates

For the derived types of `LeanObjectModelTests.DeriveTypes`: the
structure `Rec` (object and scalar fields of every kind and a proof), the
inductive `Shape` (nullary and non-nullary constructors, a type
parameter) and the recursive `Tree`. Each example uses a generated lemma
the way C or asm code reading or building the object would.

The last section is a small abstract machine: a function that switches
on a `Tree`'s tag, reads its fields through a view, and builds a new
`node` in a heap with one more object; each step is a generated lemma.
-/

namespace LeanObjectModelDeriveFieldsTests

open LeanObjectModel LeanObjectModelDeriveTypes

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

variable {view : ByteReader} {p : Nat}

/-! ## A structure: `Rec` -/

/-- An object field: the word at `p + 8` holds the `String`. -/
example {s : Rec} (h : p ⇝[A; view] s) : ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] s.name) :=
  Rec.leanField_name h

/-- The second object field, `n : Nat`, at `p + 16`. -/
example {s : Rec} (h : p ⇝[A; view] s) {q : Nat} (hq : WordAt view (p + 16) q) (hq' : q < 2 ^ 64) :
    q ⇝[A; view] s.n :=
  Rec.leanField_n_of_word h hq hq'

/-- Scalar fields, in the scalar area from `p + 24`: sorted by size, so
`count : USize` comes first (offset 0) and `small : UInt8` at offset
30. -/
example {s : Rec} (h : p ⇝[A; view] s) {bs : List UInt8} (hb : BytesAt view (p + 24) bs)
    (hl : bs.length = 8) : ∃ H, LeanRepr.repr H s.count (ScalarKind.u64.abiVal (ofLeBytes bs)) :=
  Rec.leanField_count_of_bytes h hb hl

example {s : Rec} (h : p ⇝[A; view] s) {bs : List UInt8} (hb : BytesAt view (p + 54) bs)
    (hl : bs.length = 1) : ∃ H, LeanRepr.repr H s.small (ScalarKind.u8.abiVal (ofLeBytes bs)) :=
  Rec.leanField_small_of_bytes h hb hl

/-- A scalar read pins the value: `UInt8`'s representation is its ABI
value. -/
example {s : Rec} (h : p ⇝[A; view] s) {b : UInt8} (hb : BytesAt view (p + 54) [b]) : s.small = b := by
  obtain ⟨_, hr⟩ := Rec.leanField_small_of_bytes h hb rfl
  simpa [LeanRepr.repr, ScalarKind.abiVal, ofLeBytes] using hr.symm

/-- The tag byte, at `p + 7`, and the address. -/
example {s : Rec} (h : p ⇝[A; view] s) : view (p + 7) = some (UInt8.ofNat 0) := Rec.leanTag_mk h
example {s : Rec} (h : p ⇝[A; view] s) : ObjAddrOK A p 56 := Rec.leanAddr_mk h

/-- Construction: an object with tag 0, two object fields and a 32-byte
scalar area holding the encodings. -/
example {H : LeanHeap} {w q0 q1 : Nat} {hdr : ObjHdr} {sc : List UInt8} {s : Rec}
    (hw : IsObjPtr w) (hH : H w = some (hdr, .ctor [q0, q1] sc)) (ht : hdr.tag = 0)
    (ho : hdr.other = 2) (hsc : sc.length = 32) (h0 : LeanRepr.boxed H s.name q0)
    (h1 : LeanRepr.boxed H s.n q1)
    (hsmall : LeanRepr.repr H s.small (scalarField .u8 sc 30))
    (hbig : LeanRepr.repr H s.big (scalarField .u64 sc 8))
    (hratio : LeanRepr.repr H s.ratio (scalarField .f64 sc 16))
    (hcount : LeanRepr.repr H s.count (scalarField .u64 sc 0))
    (hflag : LeanRepr.repr H s.flag (scalarField .u8 sc 31))
    (hch : LeanRepr.repr H s.ch (scalarField .u32 sc 24))
    (hhalf : LeanRepr.repr H s.half (scalarField .u16 sc 28)) :
    LeanRepr.boxed H s w :=
  Rec.leanMk_mk hw hH ht ho hsc h0 hsmall hbig hratio hcount hflag hch hhalf h1

/-- In-place update of an object field of an unshared `Rec` (the caller
holds the only reference): overwrite field 0 with a word holding the new
name. -/
example {H : LeanHeap} {ext : Nat → Nat} {q : Nat} {hdr : ObjHdr} {objs : List Nat}
    {sc : List UInt8} {s : Rec} {v : String} (hS : RCSound H ext) (hu : Uniq H p)
    (hr : Ref ext p) (hs : LeanRepr.boxed H s p) (hH : H p = some (hdr, .ctor objs sc))
    (hv : LeanRepr.boxed H v q) (hq : q ≠ p) :
    LeanRepr.boxed (H.set p (hdr, .ctor (objs.set 0 q) sc)) { s with name := v } p :=
  Rec.leanSet_name hS hu hr hs hH hv hq

/-- The derived representations are local. -/
example : LeanRepr.Local Rec := inferInstance
example : LeanRepr.Local Tree := inferInstance
example {α : Type} [LeanRepr α] [LeanRepr.Local α] : LeanRepr.Local (Shape α) := inferInstance

-- `n` has no update lemma: `pos` depends on it.
open Lean in
run_meta do
  unless (← getEnv).contains ``Rec.leanSet_name do throwError "missing Rec.leanSet_name"
  if (← getEnv).contains `LeanObjectModelDeriveTypes.Rec.leanSet_n then
    throwError "unexpected Rec.leanSet_n"

/-! ## An inductive: `Shape` -/

/-- Inversion on the tag byte: a non-scalar word whose tag reads 2 holds
a `rect`. -/
example {α : Type} [LeanRepr α] {x : Shape α} (h : p ⇝[A; view] x) (hs : ¬ IsScalar p)
    (ht : view (p + 7) = some 2) : ∃ w h' a c, x = .rect w h' a c :=
  Shape.leanInv_rect h hs ht

/-- Inversion on the boxed scalar: `box 0` holds `empty`. -/
example {α : Type} [LeanRepr α] {x : Shape α} (h : (box 0) ⇝[A; view] x) : x = .empty :=
  Shape.leanInv_empty h rfl

/-- A `circle`'s object field, of the parameter type, and its `UInt32`. -/
example {α : Type} [LeanRepr α] {r : UInt32} {l : α} (h : p ⇝[A; view] Shape.circle r l) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] l) :=
  Shape.leanField_circle_label h

example {α : Type} [LeanRepr α] {r : UInt32} {l : α} (h : p ⇝[A; view] Shape.circle r l) :
    view (p + 7) = some 1 :=
  Shape.leanTag_circle h

/-- `rect` has no object fields: its scalars start at `p + 8`, the `USize`
first, then the two `UInt16`s and the enumeration's byte. -/
example {α : Type} [LeanRepr α] {w h' : UInt16} {a : USize} {c : Color}
    (h : p ⇝[A; view] (Shape.rect w h' a c : Shape α)) {bs : List UInt8}
    (hb : BytesAt view (p + 20) bs) (hl : bs.length = 1) :
    ∃ H, LeanRepr.repr H c (ScalarKind.u8.abiVal (ofLeBytes bs)) :=
  Shape.leanField_rect_c_of_bytes h hb hl

/-! ## Fields whose type is not local

The update lemmas, `leanFrame` and the `Local` instance need the field
types' `Local` instances; without one they are not generated (by design,
with no error) and the rest are. -/

/-- A hand-written representation with no `Local` instance. -/
structure Opaque where
  val : Nat

instance : LeanRepr Opaque where
  repr _ _ v := v = .obj 1
  boxed _ _ w := w = 1

instance : LeanReprDec Opaque where
  decRepr _ _ v := inferInstanceAs (Decidable (v = .obj 1))
  decBoxed _ _ w := inferInstanceAs (Decidable (w = 1))

structure HasOpaque where
  o : Opaque
  k : UInt8
deriving LeanObjectModel.LeanRepr

example {s : HasOpaque} (h : p ⇝[A; view] s) : ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] s.o) :=
  HasOpaque.leanField_o h

open Lean in
run_meta do
  let env ← getEnv
  for n in [`LeanObjectModelDeriveFieldsTests.HasOpaque.leanSet_o,
      `LeanObjectModelDeriveFieldsTests.HasOpaque.leanFrame] do
    if env.contains n then throwError "unexpected {n}"
  unless env.contains ``HasOpaque.leanMk_mk do throwError "missing HasOpaque.leanMk_mk"

/-! ## Names and binders

Two fields whose lemma names would collide get index-based names; a
structure with a private field gets its lemmas stated with the
constructor; and an erased instance field does not stand in for the
parameter instances the generated definitions need. -/

structure Clash where
  x : String
  x_of_word : String
deriving LeanObjectModel.LeanRepr

open Lean in
run_meta do
  let env ← getEnv
  for n in [``Clash.leanFieldIdx_0_0, ``Clash.leanFieldIdx_0_0_of_word,
      ``Clash.leanFieldIdx_0_1, ``Clash.leanFieldIdx_0_1_of_word] do
    unless env.contains n do throwError "missing {n}"
  if env.contains `LeanObjectModelDeriveFieldsTests.Clash.leanField_x then
    throwError "unexpected Clash.leanField_x"

example {s : Clash} (h : p ⇝[A; view] s) : ∃ q, WordAt view (p + 16) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] s.x_of_word) :=
  Clash.leanFieldIdx_0_1 h

structure WithPrivate where
  private secret : String
  n : Nat
deriving LeanObjectModel.LeanRepr

example {a : String} {b : Nat} (h : p ⇝[A; view] WithPrivate.mk a b) :
    ∃ q, WordAt view (p + 16) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] b) :=
  WithPrivate.leanField_n h

/-- A `Prop` class that a `LeanRepr` instance gives. -/
class Good (α : Type) : Prop where

instance {α : Type} [LeanRepr α] : Good α := ⟨⟩

/-- Represented only under `Good α`. -/
structure Wrap (α : Type) where
  val : Nat

instance {α : Type} [Good α] : LeanRepr (Wrap α) where
  repr _ _ v := v = .obj 1
  boxed _ _ w := w = 1

instance {α : Type} [Good α] : LeanReprDec (Wrap α) where
  decRepr _ _ v := inferInstanceAs (Decidable (v = .obj 1))
  decBoxed _ _ w := inferInstanceAs (Decidable (w = 1))

/-- The erased `[g : Good α]` would find `LeanRepr (Wrap α)`, but the
generated definitions drop it: `[LeanRepr α]` stays required. -/
structure UsesGood (α : Type) where
  [g : Good α]
  w : Wrap α
deriving LeanObjectModel.LeanRepr

example {α : Type} [LeanRepr α] : LeanRepr (UsesGood α) := inferInstance

/-- A fallback name that a field already has, and constructors whose
tag lemmas would collide (with another constructor's, and with each
other's last name component). -/
structure Clash2 where
  x : String
  x_of_word : String
  leanFieldIdx_0_0 : String
deriving LeanObjectModel.LeanRepr

inductive Clash3 where
  | node (n : Nat)
  | leanTag_node (n : Nat)
  | inner.foo (n : Nat)
  | outer.foo (n : Nat)
deriving LeanObjectModel.LeanRepr

open Lean in
run_meta do
  let env ← getEnv
  for n in [``Clash2.leanFieldIdx_0_0', ``Clash2.leanFieldIdx_0_0_of_word',
      ``Clash2.leanField_leanFieldIdx_0_0, ``Clash3.leanTag_node, ``Clash3.leanTag_leanTag_node,
      ``Clash3.leanTagIdx_2, ``Clash3.leanTagIdx_3, ``Clash3.leanInvIdx_3] do
    unless env.contains n do throwError "missing {n}"

/-- Repeated binder names in a constructor. -/
inductive Twice where
  | nums (a : Nat) (a : String)
  | none
deriving LeanObjectModel.LeanRepr

example {H : LeanHeap} {w q0 q1 : Nat} {hdr : ObjHdr} {sc : List UInt8} {a : Nat} {b : String}
    (hw : IsObjPtr w) (hH : H w = some (hdr, .ctor [q0, q1] sc)) (ht : hdr.tag = 0)
    (ho : hdr.other = 2) (hsc : sc.length = 0) (h0 : LeanRepr.boxed H a q0)
    (h1 : LeanRepr.boxed H b q1) : LeanRepr.boxed H (Twice.nums a b) w :=
  Twice.leanMk_nums hw hH ht ho hsc h0 h1

/-- A class with stored fields: its lemmas use the constructor. -/
class RecClass (α : Type) where
  a : α
  b : UInt32
deriving LeanObjectModel.LeanRepr

example {α : Type} [LeanRepr α] {a : α} {b : UInt32} (h : p ⇝[A; view] RecClass.mk a b) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] a) :=
  RecClass.leanField_a h

/-- An update of a field of the parameter type stays in the same type. -/
structure Parametric (α : Type) where
  a : α
  b : Nat
deriving LeanObjectModel.LeanRepr

example {α : Type} [LeanRepr α] [LeanRepr.Local α] {H : LeanHeap} {ext : Nat → Nat} {q : Nat}
    {hdr : ObjHdr} {objs : List Nat} {sc : List UInt8} {s : Parametric α} {v : α}
    (hS : RCSound H ext) (hu : Uniq H p) (hr : Ref ext p) (hs : LeanRepr.boxed H s p)
    (hH : H p = some (hdr, .ctor objs sc)) (hv : LeanRepr.boxed H v q) (hq : q ≠ p) :
    LeanRepr.boxed (H.set p (hdr, .ctor (objs.set 0 q) sc)) { s with a := v } p :=
  Parametric.leanSet_a hS hu hr hs hH hv hq

/-! ## Many constructors and many fields

No cap on the constructors or the fields: each inversion lemma is one
step through the constructor index (`T.leanCtorWord`), and each update
lemma through the list of the representation's conjuncts
(`T.leanConjs`), so their total size grows linearly in the lemmas'
statements. -/

/-- Forty constructors, four of them objects (tags 0, 1, 38 and 39). -/
inductive Many where
  | obj (n : Nat)
  | pair (a : String) (b : UInt8)
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11
  | c12 | c13 | c14 | c15 | c16 | c17 | c18 | c19 | c20 | c21 | c22 | c23
  | c24 | c25 | c26 | c27 | c28 | c29 | c30 | c31 | c32 | c33 | c34 | c35
  | last (n : Nat)
  | final (s : String) (k : UInt16)
deriving LeanObjectModel.LeanRepr

example {x : Many} (h : p ⇝[A; view] x) (hs : ¬ IsScalar p) (ht : view (p + 7) = some (UInt8.ofNat 39)) :
    ∃ s k, x = .final s k :=
  Many.leanInv_final h hs ht

example {x : Many} (h : p ⇝[A; view] x) (hp : p = box 37) : x = .c35 :=
  Many.leanInv_c35 h hp

/-- Forty object fields and a scalar. -/
structure Wide where
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat
  f8 : Nat
  f9 : Nat
  f10 : Nat
  f11 : Nat
  f12 : Nat
  f13 : Nat
  f14 : Nat
  f15 : Nat
  f16 : Nat
  f17 : Nat
  f18 : Nat
  f19 : Nat
  f20 : Nat
  f21 : Nat
  f22 : Nat
  f23 : Nat
  f24 : Nat
  f25 : Nat
  f26 : Nat
  f27 : Nat
  f28 : Nat
  f29 : Nat
  f30 : Nat
  f31 : Nat
  f32 : Nat
  f33 : Nat
  f34 : Nat
  f35 : Nat
  f36 : Nat
  f37 : Nat
  f38 : Nat
  f39 : Nat
  k : UInt8
deriving LeanObjectModel.LeanRepr

example {H : LeanHeap} {ext : Nat → Nat} {q : Nat} {hdr : ObjHdr} {objs : List Nat}
    {sc : List UInt8} {s : Wide} {v : Nat} (hS : RCSound H ext) (hu : Uniq H p) (hr : Ref ext p)
    (hs : LeanRepr.boxed H s p) (hH : H p = some (hdr, .ctor objs sc)) (hv : LeanRepr.boxed H v q)
    (hq : q ≠ p) :
    LeanRepr.boxed (H.set p (hdr, .ctor (objs.set 39 q) sc)) { s with f39 := v } p :=
  Wide.leanSet_f39 hS hu hr hs hH hv hq

example {s : Wide} (h : p ⇝[A; view] s) {bs : List UInt8} (hb : BytesAt view (p + 328) bs)
    (hl : bs.length = 1) : ∃ H, LeanRepr.repr H s.k (ScalarKind.u8.abiVal (ofLeBytes bs)) :=
  Wide.leanField_k_of_bytes h hb hl

-- `deriving.leanRepr.lemmas.lenient` changes nothing for a type whose
-- lemmas all elaborate.
set_option deriving.leanRepr.lemmas.lenient true in
structure Lenient where
  a : String
  b : UInt8
deriving LeanObjectModel.LeanRepr

open Lean in
run_meta do
  let env ← getEnv
  for n in [``Lenient.leanSet_a, ``Lenient.leanField_b, ``Many.leanInv_obj, ``Many.leanInv_c0, ``Many.leanField_pair_b, ``Wide.leanSet_f0,
      ``Wide.leanLocal] do
    unless env.contains n do throwError "missing {n}"

/-- An instance parameter, passed to the projections. -/
structure InstParam [i : Inhabited Nat] where
  n : Nat
  k : UInt8
deriving LeanObjectModel.LeanRepr

example [Inhabited Nat] {s : InstParam} (h : p ⇝[A; view] s) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] s.n) :=
  InstParam.leanField_n h

/-- A wrapper is local, and so is a type storing one. -/
structure Wrapped where
  n : Nat
deriving LeanObjectModel.LeanRepr

structure HoldsWrapped where
  w : Wrapped
  k : UInt8
deriving LeanObjectModel.LeanRepr

example : LeanRepr.Local Wrapped := inferInstance
example : LeanRepr.Local HoldsWrapped := inferInstance

/-- A constructor named `leanFrame`: the locality proof takes the fallback
name. -/
inductive FrameClash where
  | leanFrame (n : Nat)
  | other (s : String)
deriving LeanObjectModel.LeanRepr

example : LeanRepr.Local FrameClash := inferInstance

/-- A field whose type depends on an earlier field, with a
higher-priority instance at the projection: the lemmas use the
constructor form, with the representation's instance. -/
def Family (_ : Nat) : Type := String

instance (n : Nat) : LeanRepr (Family n) := inferInstanceAs (LeanRepr String)
instance (n : Nat) : LeanReprDec (Family n) := inferInstanceAs (LeanReprDec String)

structure Dep where
  n : Nat
  d : Family n

instance (priority := high) {s : Dep} : LeanRepr (Family s.n) where
  repr _ _ _ := False
  boxed _ _ _ := False

deriving instance LeanObjectModel.LeanRepr for Dep

example {a : Nat} {b : Family a} (h : p ⇝[A; view] Dep.mk a b) :
    ∃ q, WordAt view (p + 16) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] b) :=
  Dep.leanField_d h

/-- A constructor-local instance a later field's representation needs:
deriving succeeds (the lemmas that cannot use it are not generated). -/
class Tagged (α : Type) : Prop where

instance {α : Type} [Tagged α] : LeanRepr (Wrap α) where
  repr _ _ v := v = .obj 3
  boxed _ _ w := w = 3

instance {α : Type} [Tagged α] : LeanReprDec (Wrap α) where
  decRepr _ _ v := inferInstanceAs (Decidable (v = .obj 3))
  decBoxed _ _ w := inferInstanceAs (Decidable (w = 3))

inductive LocalInst (α : Type) where
  | mk [c : Tagged α] (w : Wrap α)
  | none
deriving LeanObjectModel.LeanRepr

example {α : Type} [LeanRepr α] : LeanRepr (LocalInst α) := inferInstance

/-- The generated instance is `T.leanLocal`, so a hand-written one with
Lean's default name can coexist; and `deriving.leanRepr.local false`
leaves the instance out (the lemmas, `leanFrame` included, stay). -/
structure HandLocal where
  n : Nat
deriving LeanObjectModel.LeanRepr

instance instLocalHandLocal : LeanRepr.Local HandLocal := HandLocal.leanLocal

set_option deriving.leanRepr.local false in
structure NoLocal where
  s : String
  k : UInt8
deriving LeanObjectModel.LeanRepr

open Lean in
run_meta do
  let env ← getEnv
  unless env.contains ``NoLocal.leanFrame do throwError "missing NoLocal.leanFrame"
  if env.contains `LeanObjectModelDeriveFieldsTests.NoLocal.leanLocal then
    throwError "unexpected NoLocal.leanLocal"

/-- A wrapper whose field is named `leanLocal`: the instance takes the
fallback name. -/
structure WrapLL where
  leanLocal : Nat
deriving LeanObjectModel.LeanRepr

example : LeanRepr.Local WrapLL := inferInstance

-- `deriving.leanRepr.lemmas false`: no lemmas, so a hand-written
-- `leanFrame` keeps its name.
set_option deriving.leanRepr.lemmas false in
structure NoLemmas where
  s : String
  k : UInt8
deriving LeanObjectModel.LeanRepr

theorem NoLemmas.leanFrame : True := trivial

example : LeanReprDec NoLemmas := inferInstance

/-! ## Shapes the generator once got wrong

A structure too wide for instance search on its decidable boxed
predicate; a field whose type depends on another only through an
`abbrev` that ignores it; a scalar field whose `repr` reads the heap only
for values never stored; an explicit field of a class type; a directly
recursive structure; a helper name that the current namespace shadows;
`include`d section variables; a `match_pattern` name that a generated
binder could be read as; instances from section variables; a class with
an instance parameter; a dependency through a definition that ignores
its argument; and a type without `ctorIdx`. -/

namespace Regress

set_option deriving.leanRepr.lemmas false in
/-- Eighty fields: `leanDecBoxed` still elaborates. -/
structure W80 where
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat
  f8 : Nat
  f9 : Nat
  f10 : Nat
  f11 : Nat
  f12 : Nat
  f13 : Nat
  f14 : Nat
  f15 : Nat
  f16 : Nat
  f17 : Nat
  f18 : Nat
  f19 : Nat
  f20 : Nat
  f21 : Nat
  f22 : Nat
  f23 : Nat
  f24 : Nat
  f25 : Nat
  f26 : Nat
  f27 : Nat
  f28 : Nat
  f29 : Nat
  f30 : Nat
  f31 : Nat
  f32 : Nat
  f33 : Nat
  f34 : Nat
  f35 : Nat
  f36 : Nat
  f37 : Nat
  f38 : Nat
  f39 : Nat
  f40 : Nat
  f41 : Nat
  f42 : Nat
  f43 : Nat
  f44 : Nat
  f45 : Nat
  f46 : Nat
  f47 : Nat
  f48 : Nat
  f49 : Nat
  f50 : Nat
  f51 : Nat
  f52 : Nat
  f53 : Nat
  f54 : Nat
  f55 : Nat
  f56 : Nat
  f57 : Nat
  f58 : Nat
  f59 : Nat
  f60 : Nat
  f61 : Nat
  f62 : Nat
  f63 : Nat
  f64 : Nat
  f65 : Nat
  f66 : Nat
  f67 : Nat
  f68 : Nat
  f69 : Nat
  f70 : Nat
  f71 : Nat
  f72 : Nat
  f73 : Nat
  f74 : Nat
  f75 : Nat
  f76 : Nat
  f77 : Nat
  f78 : Nat
  f79 : Nat
deriving LeanRepr

example : LeanReprDec W80 := inferInstance

/-- Ignores its argument. -/
abbrev Fam (_ : Nat) := String

/-- `d`'s type mentions `n` only through `Fam`, so `n` has an update lemma. -/
structure DepA where
  n : Nat
  d : Fam n
deriving LeanRepr

/-- A scalar whose `repr` reads the heap, but only at an object word, never
at a stored scalar. -/
structure U8h where
  v : UInt8

instance : LeanRepr U8h where
  repr H x v := match v with
    | .u8 b => b = x.v
    | .obj w => H w = none
    | _ => False
  boxed _ x w := w = box x.v.toNat

instance : LeanReprDec U8h where
  decRepr H x v := by
    unfold LeanRepr.repr instLeanReprU8h
    dsimp only
    split <;> infer_instance
  decBoxed _ x w := inferInstanceAs (Decidable (w = _))

/-- Stores a `U8h`. -/
structure HasU8h where
  a : Nat
  u : U8h
deriving LeanRepr

/-- A class. -/
class Tg (α : Type) : Prop where

/-- Represented only under `Tg α`. -/
structure Wr (α : Type) where
  val : Nat

instance {α : Type} [Tg α] : LeanRepr (Wr α) where
  repr _ _ v := v = .obj 3
  boxed _ _ w := w = 3

instance {α : Type} [Tg α] : LeanReprDec (Wr α) where
  decRepr _ _ v := inferInstanceAs (Decidable (v = .obj 3))
  decBoxed _ _ w := inferInstanceAs (Decidable (w = 3))

/-- An explicit class-typed field the next field's representation uses. -/
structure ExplCls (α : Type) where
  tag : Tg α
  w : Wr α
deriving LeanRepr

example {α : Type} [LeanRepr α] [LeanReprDec α] : LeanReprDec (ExplCls α) := inferInstance

/-- Directly recursive (and so only built by `partial` or never). -/
structure RecS where
  n : Nat
  tail : RecS
deriving LeanRepr

/-- Derived from another namespace. -/
structure RootS where
  a : String
  b : UInt8

namespace Client
/-- Shadows the generated helper's name relative to this namespace. -/
def RootS.leanConjsLocal : Nat := 0
deriving instance LeanRepr for Regress.RootS
end Client

section
variable (k : Nat)
include k
/-- Derived with an `include`d variable. -/
structure InclS where
  a : String
  b : UInt8
deriving LeanRepr
end

/-- A pattern a binder named `y0` would match. -/
@[match_pattern] def y0 : Nat := 0

/-- Its helpers bind constructor fields. -/
structure MP where
  a : Nat
  b : UInt8
deriving LeanRepr

/-- A type the section's instance variables give a representation. -/
structure C0 where
  n : Nat

section
variable [LeanRepr C0] [LeanReprDec C0]

/-- Its lemmas take the section's instances. -/
inductive S1 where
  | obj (x : C0)
  | none
deriving LeanRepr

example [LeanRepr C0] [LeanReprDec C0] {x : S1} (h : p ⇝[A; view] x) (hs : ¬ IsScalar p)
    (ht : view (p + 7) = some 0) : ∃ y, x = .obj y :=
  S1.leanInv_obj h hs ht
end

section
variable [LeanRepr C0] [LeanReprDec C0] [LeanRepr.Local C0]

/-- Its locality from the section's `Local` instance. -/
structure SC where
  c : C0
  k : UInt8
deriving LeanRepr
end

/-- A `Prop` class. -/
class PK : Prop where

instance : PK := ⟨⟩

/-- An instance parameter and a private field: the update stated with
`{ s with … }`. -/
structure PF [PK] where
  n : Nat
  private m : Nat
deriving LeanRepr

section
variable [Inhabited Bool]

omit [Inhabited Bool] in
/-- Its lemmas do not take the omitted instance. -/
structure OB where
  n : Nat
  b : UInt8
deriving LeanRepr

end

open Lean in
run_meta do
  if ((← getConstInfo ``OB.leanSet_n).type.find? (·.isConstOf ``Inhabited)).isSome then
    throwError "OB.leanSet_n takes the omitted instance"

/-- A class with an instance parameter. -/
class Cls [i : Inhabited Nat] where
  a : Nat
  b : Nat
deriving LeanRepr

/-- Ignores its argument, not reducibly. -/
def FamD (_ : Nat) : Type := String

instance {n : Nat} : LeanRepr (FamD n) := inferInstanceAs (LeanRepr String)
instance {n : Nat} : LeanReprDec (FamD n) := inferInstanceAs (LeanReprDec String)
instance {n : Nat} : LeanRepr.Local (FamD n) := inferInstanceAs (LeanRepr.Local String)

/-- `d`'s type mentions `n` only through `FamD`, so `n` has an update lemma. -/
structure DepF where
  n : Nat
  d : FamD n
deriving LeanRepr

/-- Derived from a namespace with its own `RT.leanFrame`. -/
structure RT where
  a : Nat
  b : UInt8

namespace Client
/-- Shadows the generated theorem's name relative to this namespace. -/
def RT.leanFrame : Nat := 0
deriving instance LeanRepr for Regress.RT
end Client

set_option genCtorIdx false in
/-- Without `ctorIdx`: the inversions match, binding `y0`. -/
inductive GI where
  | a (n : Nat)
  | b
deriving LeanRepr

open Lean in
run_meta do
  let env ← getEnv
  for n in [``SC.leanSet_c, ``SC.leanFrame, ``SC.leanLocal, ``PF.leanSet_n, ``OB.leanSet_n,
      ``DepA.leanSet_n, ``Cls.leanSet_a, ``Cls.leanFrame, ``DepF.leanSet_n,
      ``RT.leanLocal, ``GI.leanInv_a, ``HasU8h.leanFrame, ``HasU8h.leanSet_a,
      ``RecS.leanField_n, ``RecS.leanFrame, ``RootS.leanSet_a, ``RootS.leanFrame,
      ``InclS.leanSet_a, ``InclS.leanFrame, ``MP.leanFrame, ``MP.leanSet_a] do
    unless env.contains n do throwError "missing {n}"

end Regress

/-! ## An abstract machine: mirror a `Tree` node

The C function

```c
lean_object * mirror1(b_lean_obj_arg t) {   // t is borrowed
  if (lean_is_scalar(t) || lean_ptr_tag(t) != 1) return ...;
  lean_object * l = lean_ctor_get(t, 0), * r = lean_ctor_get(t, 1);
  uint32_t v = lean_ctor_get_uint32(t, 2 * sizeof(void *));
  lean_object * n = lean_alloc_ctor(1, 2, 4);
  lean_ctor_set(n, 0, r); lean_ctor_set(n, 1, l);
  lean_ctor_set_uint32(n, 2 * sizeof(void *), v);
  ...
}
```

reads through a view (the tag, the two words, the four scalar bytes) and
then builds an object. Each step is a generated lemma. -/

/-- The reads: after the tag check, `t` is a `node`, and the words and
bytes read are its fields. -/
example {t : Tree} (h : p ⇝[A; view] t) (hs : ¬ IsScalar p) (ht : view (p + 7) = some 1)
    {ql qr : Nat} (hl : WordAt view (p + 8) ql) (hl' : ql < 2 ^ 64)
    (hr : WordAt view (p + 16) qr) (hr' : qr < 2 ^ 64)
    {bs : List UInt8} (hb : BytesAt view (p + 24) bs) (hbl : bs.length = 4) :
    ∃ l v r, t = .node l v r ∧ (ql ⇝[A; view] l) ∧ (qr ⇝[A; view] r) ∧
      v = UInt32.ofNat (ofLeBytes bs) := by
  obtain ⟨l, v, r, rfl⟩ := Tree.leanInv_node h hs ht
  refine ⟨l, v, r, rfl, Tree.leanField_node_l_of_word h hl hl',
    Tree.leanField_node_r_of_word h hr hr', ?_⟩
  obtain ⟨_, hv⟩ := Tree.leanField_node_v_of_bytes h hb hbl
  simpa [LeanRepr.repr, ScalarKind.abiVal] using hv.symm

/-- The build, in the heap model: the old node's fields hold `l`, `v` and
`r`; the new object at a fresh `w` (outside the fields' footprints) with
tag 1, the words swapped and the same scalar area holds `node r v l`. -/
example {H : LeanHeap} {hdr hdr' : ObjHdr} {ql qr w : Nat} {sc : List UInt8} {l r : Tree}
    {v : UInt32} (hx : LeanRepr.boxed H (Tree.node l v r) p)
    (hH : H p = some (hdr, .ctor [ql, qr] sc)) (hw : IsObjPtr w)
    (hfl : ∀ a, Footprint H ql a → a ≠ w) (hfr : ∀ a, Footprint H qr a → a ≠ w)
    (ht : hdr'.tag = 1) (ho : hdr'.other = 2) :
    LeanRepr.boxed (H.set w (hdr', .ctor [qr, ql] sc)) (Tree.node r v l) w := by
  obtain ⟨-, -, -, -, hsl, hl, hv, hr⟩ := CtorObjAt.of_at (t := 1) (n := 2) (s := 4) hx hH
  exact Tree.leanMk_node hw (by simp [LeanHeap.set]) ht ho hsl
    (LeanRepr.boxed_set_of_not_footprint hfr hr) hv (LeanRepr.boxed_set_of_not_footprint hfl hl)

end LeanObjectModelDeriveFieldsTests
