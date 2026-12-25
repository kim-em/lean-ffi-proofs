/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.DeriveTypes
import LeanObjectModelTests.CallCheck

/-!
# The fixture check (PLAN.md, *Testing*)

`fixturecheck DUMP` reads the output of `fixtures/dump.c`, which
holds the bytes of objects built by the pinned runtime, by Lean's compiled
code (static closed terms included), and read back from compacted
regions. For each fixture
it decodes the objects into a `LeanHeap` and checks, by evaluating the
trusted definitions' decision procedures:
- every object is `ObjAt` its address in the dumped bytes (`Obj.WF`
  included), and its `Obj.extent` is the runtime's `lean_object_byte_size`;
- the heap is closed and disjoint, so `Encodes A H rd` holds;
- the root represents the expected Lean value (`LeanRepr.boxed` and
  `LeanRepr.repr`), and does not represent a different one. Closures,
  thunks and tasks have no `LeanRepr`; for them the check is of their
  function pointer, arity and fixed arguments (`closureAt`, against the
  dumped `fn` addresses), or their kind and object slots (`sealedAt`);
- every builtin scalar type's boundary values, passed unboxed between C
  and Lean's compiled code across an `@[export]` and an `@[extern]`
  boundary in both directions: the C value is the `AbiVal` that
  `LeanRepr.repr` relates to the Lean value and to no other (`Abi`).
-/

open LeanObjectModel

/-- The address profile these checks run at: the host's (`CallCheck.A`). -/
private abbrev A : AddrProfile := CallCheck.A

/-! Values of the derived types (`LeanObjectModelTests.DeriveTypes`), as
`fixtures/Values.lean` builds them at `n = 5`, and for each, the values
that differ from it in exactly one stored field (every stored field in
turn), none of which the fixture may represent: a derived predicate that
dropped or misplaced a field's constraint would accept one of them. -/
namespace Derived
open LeanObjectModelDeriveTypes

def rec5 : Rec :=
  { name := "5", small := 200, big := 0x5555555555555555, ratio := Float.ofBits 0x3ff4000000000000,
    count := 5000, flag := true, ch := Char.ofNat 0xe5, half := 0x5005, n := 6, pos := by omega }

def rec5Off : List Rec :=
  [{ rec5 with name := "6" }, { rec5 with small := 201 }, { rec5 with big := 0x5555555555555554 },
   { rec5 with ratio := Float.ofBits 0x3ff4000000000001 }, { rec5 with count := 5001 },
   { rec5 with flag := false }, { rec5 with ch := Char.ofNat 0xe6 }, { rec5 with half := 0x5004 },
   { rec5 with n := 7, pos := by omega }]

def shapes (r : UInt32) (l : Nat) (w h : UInt16) (a : USize) (c : Color) (bits : UInt64)
    (scale : UInt32) : List (Shape Nat) :=
  [.empty, .circle r l, .rect w h a c, .big bits (Float32.ofBits scale)]

def shapes5 : List (Shape Nat) := shapes 0x05050505 5 5 6 35 .blue 0x5000000000000000 0x40200000

def shapes5Off : List (List (Shape Nat)) :=
  [.circle 0 0 :: shapes5.tail,
   shapes 0x05050504 5 5 6 35 .blue 0x5000000000000000 0x40200000,
   shapes 0x05050505 6 5 6 35 .blue 0x5000000000000000 0x40200000,
   shapes 0x05050505 5 4 6 35 .blue 0x5000000000000000 0x40200000,
   shapes 0x05050505 5 5 7 35 .blue 0x5000000000000000 0x40200000,
   shapes 0x05050505 5 5 6 36 .blue 0x5000000000000000 0x40200000,
   shapes 0x05050505 5 5 6 35 .green 0x5000000000000000 0x40200000,
   shapes 0x05050505 5 5 6 35 .blue 0x5000000000000001 0x40200000,
   shapes 0x05050505 5 5 6 35 .blue 0x5000000000000000 0x40200001]

def lit (w h : UInt16) (a : USize) (c : Color) (r : UInt32) (l : Nat) (bits : UInt64)
    (scale : UInt32) : List (Shape Nat) :=
  [.rect w h a c, .circle r l, .big bits (Float32.ofBits scale)]

def lit0 : List (Shape Nat) := lit 1 2 3 .green 5 6 7 0

def litOff : List (List (Shape Nat)) :=
  [lit 0 2 3 .green 5 6 7 0, lit 1 3 3 .green 5 6 7 0, lit 1 2 4 .green 5 6 7 0,
   lit 1 2 3 .blue 5 6 7 0, lit 1 2 3 .green 4 6 7 0, lit 1 2 3 .green 5 7 7 0,
   lit 1 2 3 .green 5 6 8 0, lit 1 2 3 .green 5 6 7 1]

def colors5Off : List (List Color) := [[.red, .blue], [.green, .green]]

def tree (a : UInt8) (v : UInt32) (b : UInt8) (v2 : UInt32) (c : UInt8) : Tree :=
  .node (.leaf a) v (.node (.leaf b) v2 (.leaf c))

def tree5 : Tree := tree 5 5000 1 2 3

def tree5Off : List Tree :=
  [tree 4 5000 1 2 3, tree 5 5001 1 2 3, tree 5 5000 0 2 3, tree 5 5000 1 3 3, tree 5 5000 1 2 4]

def meters (v : UInt64) (h : v ≠ 0xffffffffffffffff) : Meters := ⟨v, h⟩

end Derived

structure DObj where
  addr : Nat
  size : Nat
  scalars : Nat
  /-- The dumped bytes; `none` for one the dumper did not read. -/
  bytes : Array (Option UInt8)

structure Fixture where
  name : String
  root : Nat
  objs : List DObj

/-- A scalar passed unboxed (`abi DIR T INDEX KIND BITS`): entry `index`
of type `ty`'s table, returned by Lean (`dir = "ret"`) or passed by Lean
to an `@[extern]` C function (`"ext"`), with its C type's `AbiVal`
constructor `kind` and its bits. -/
structure AbiRec where
  dir : String
  ty : String
  index : Nat
  kind : String
  bits : Nat

/-- The dump's records: the fixtures, the addresses of named C
functions (`fn NAME ADDR`), and the unboxed scalars. -/
structure Dump where
  fixtures : List Fixture
  fns : List (String × Nat)
  abis : List AbiRec := []

def hexVal (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

def hexBytes (s : String) : Option (Array (Option UInt8)) := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := #[]
  for i in [0:cs.size / 2] do
    if cs[2*i]! == '-' && cs[2*i+1]! == '-' then out := out.push none; continue
    let some v := hexVal (String.ofList [cs[2*i]!, cs[2*i+1]!]) | return none
    out := out.push (some (UInt8.ofNat v))
  return some out

def parse (text : String) : Except String Dump := do
  let mut fs : Array Fixture := #[]
  let mut fns : List (String × Nat) := []
  let mut abis : Array AbiRec := #[]
  for line in text.splitOn "\n" do
    match line.splitOn " " with
    | ["abi", dir, ty, i, kind, bits] =>
      if i.isEmpty || bits.isEmpty then throw s!"bad abi line {line}"
      let (some index, some bits) := (hexVal i, hexVal bits) | throw s!"bad abi line {line}"
      abis := abis.push { dir, ty, index, kind, bits }
    | ["fn", name, a] =>
      let some a := hexVal a | throw s!"bad fn line {line}"
      fns := fns ++ [(name, a)]
    | ["fixture", name, root] =>
      let some r := hexVal root | throw s!"bad root in {line}"
      fs := fs.push { name, root := r, objs := [] }
    | ["obj", a, n, ss, bs] =>
      let (some a, some n, some ss, some bs) := (hexVal a, hexVal n, hexVal ss, hexBytes bs)
        | throw s!"bad obj line {line.take 40}"
      if bs.size > n then throw s!"more bytes than the extent in {line.take 40}"
      let some f := fs.back? | throw "obj before fixture"
      fs := fs.pop.push { f with objs := f.objs ++ [{ addr := a, size := n, scalars := ss, bytes := bs }] }
    | [""] => pure ()
    | _ => throw s!"unparsed line {line.take 40}"
  return ⟨fs.toList, fns, abis.toList⟩

/-- The dumped bytes: each object's salient bytes, and nothing else. -/
def reader (objs : List DObj) : ByteReader := fun a =>
  objs.findSome? fun o => if o.addr ≤ a ∧ a < o.addr + o.bytes.size then (o.bytes[a - o.addr]?).join else none

/-- Decode an object from its dumped bytes, as the runtime lays it out. -/
def decode (o : DObj) : Option Obj := do
  let slice (a b : Nat) : Option (List UInt8) :=
    if a ≤ b ∧ b ≤ o.bytes.size then (o.bytes.extract a b).toList.mapM id else none
  let le (off n : Nat) : Option Nat := (slice off (off + n)).map ofLeBytes
  let rc32 ← le 0 4
  let rc : Int := if rc32 < 2 ^ 31 then rc32 else (rc32 : Int) - 2 ^ 32
  let hdr : ObjHdr := ⟨rc, ← le 4 2, ← le 6 1, ← le 7 1⟩
  if hdr.tag ≤ Layout.maxCtorTag then
    let n := hdr.other
    let objs ← (List.range n).mapM fun i => le (8 + 8 * i) 8
    let sc ← slice (8 + 8 * n) (8 + 8 * n + o.scalars)
    return (hdr, .ctor objs sc)
  else if hdr.tag = Layout.tagArray then
    let size ← le 8 8
    let elems ← (List.range size).mapM fun i => le (24 + 8 * i) 8
    return (hdr, .array (← le 16 8) elems)
  else if hdr.tag = Layout.tagScalarArray then
    let size ← le 8 8
    return (hdr, .sarray (← le 16 8) (← slice 24 (24 + size * hdr.elemSize)))
  else if hdr.tag = Layout.tagString then
    let size ← le 8 8
    if size = 0 then none
    return (hdr, .string (← le 16 8) (← le 24 8) (← slice 32 (32 + size - 1)))
  else if hdr.tag = Layout.tagClosure then
    let n ← le 18 2
    return (hdr, .closure (← le 8 8) (← le 16 2) (← (List.range n).mapM fun i => le (24 + 8 * i) 8))
  else if hdr.tag = Layout.tagThunk then
    return (hdr, .sealed .thunk o.size [← le 8 8, ← le 16 8])
  else if hdr.tag = Layout.tagRef then
    return (hdr, .sealed .ref o.size [← le 8 8])
  else if hdr.tag = Layout.tagTask then
    return (hdr, .sealed .task o.size [← le 8 8])
  else none

/-- The check of one fixture's heap, and the heap: each object decodes
and is `ObjAt` its bytes with the runtime's extent, and the heap is
`Encodes`d, decided through `EncodesList` (`encodes_ofList_iff`). -/
def checkObjs (name : String) (objs : List DObj) : Except String LeanHeap := do
  let rd := reader objs
  let mut decoded : List (Nat × Obj) := []
  for o in objs do
    let some obj := decode o | throw s!"{name}: cannot decode the object at {o.addr}"
    unless decide (ObjAt A rd o.addr obj) do
      throw s!"{name}: the object at {o.addr} is not ObjAt its bytes: {repr obj}"
    unless obj.extent = o.size do
      throw s!"{name}: extent {obj.extent} but lean_object_byte_size {o.size} at {o.addr}"
    decoded := decoded ++ [(o.addr, obj)]
  unless (decoded.map (·.1)).Nodup do throw s!"{name}: an address is dumped twice"
  unless decide (EncodesList A decoded rd) do throw s!"{name}: the heap is not Encodes"
  return .ofList decoded

def checkHeap (f : Fixture) : Except String LeanHeap := checkObjs f.name f.objs

/-- The root represents `x` (`boxed`, and `repr` at an object word). -/
def holds {α : Type} [LeanRepr α] [LeanReprDec α] (x : α) (H : LeanHeap) (w : Nat) : Bool :=
  decide (LeanRepr.boxed H x w) && decide (LeanRepr.repr H x (.obj w))

/-- Either relation accepts `x` at the root: `boxed`, or `repr` at the
object word, each checked on its own. -/
def accepts {α : Type} [LeanRepr α] [LeanReprDec α] (x : α) (H : LeanHeap) (w : Nat) : Bool :=
  decide (LeanRepr.boxed H x w) || decide (LeanRepr.repr H x (.obj w))

/-- Either relation accepts one of `xs` at the root. -/
def holdsAny {α : Type} [LeanRepr α] [LeanReprDec α] (xs : List α) (H : LeanHeap) (w : Nat) : Bool :=
  xs.any (accepts · H w)

/-- The 64-bit payload of a boxed `uint64_t` at `w`. -/
def rawU64 (H : LeanHeap) (w : Nat) : Option Nat :=
  match H w with
  | some (_, .ctor [] bs) => if bs.length = 8 then some (ofLeBytes bs) else none
  | _ => none

/-- The object at `w` is a closure whose function pointer, arity and
fixed arguments satisfy `p`. -/
def closureAt (p : Nat → Nat → List Nat → LeanHeap → Bool) (H : LeanHeap) (w : Nat) : Bool :=
  match H w with
  | some (_, .closure fn ar fs) => p fn ar fs H
  | _ => false

/-- The object at `w` is a sealed object of kind `k` whose slots satisfy `p`. -/
def sealedAt (k : OpaqueKind) (p : LeanHeap → List Nat → Bool) (H : LeanHeap) (w : Nat) : Bool :=
  match H w with
  | some (_, .sealed k' _ fs) => k' == k && p H fs
  | _ => false

/-- The object at `w` is a constructor with no object fields whose scalar
area is `bs`, of extent `n`. -/
def ctorBytes (bs : List UInt8) (n : Nat) (H : LeanHeap) (w : Nat) : Bool :=
  match H w with
  | some (h, .ctor [] sc) => sc == bs && h.csSz == n && Obj.extent (h, ObjBody.ctor [] sc) == n
  | _ => false

/-- A `BaseIO` scalar result `x`, returned as the C value `mk r` and
boxed by the dumper: `BaseIOResult` at that value, and `boxed` at the
box; not `BaseIOResult` at the box's object word. -/
def baseIOScalar {α : Type} [LeanRepr α] [LeanReprDec α] (x : α) (mk : UInt64 → AbiVal)
    (H : LeanHeap) (w : Nat) : Bool :=
  match rawU64 H w with
  | some r => decide (BaseIOResult H x (mk (UInt64.ofNat r))) && decide (LeanRepr.boxed H x w) &&
      !decide (BaseIOResult H x (.obj w))
  | none => false

/-- Either relation accepts `x` for the dumped scalar result: `BaseIOResult`
at the C value read from the box, or `boxed` at the box, each on its own. -/
def baseIOScalarAccepts {α : Type} [LeanRepr α] [LeanReprDec α] (x : α) (mk : UInt64 → AbiVal)
    (H : LeanHeap) (w : Nat) : Bool :=
  match rawU64 H w with
  | some r => decide (BaseIOResult H x (mk (UInt64.ofNat r))) || decide (LeanRepr.boxed H x w)
  | none => true

/-- The root is the `EIO` result `r` (`EIOResult`). -/
def eio {ε α : Type} [LeanRepr ε] [LeanReprDec ε] [LeanRepr α] [LeanReprDec α] (r : Except ε α)
    (H : LeanHeap) (w : Nat) : Bool :=
  decide (EIOResult H r (.obj w))

/-- The root is an `ok` result of `a` (`IOResultOk`). -/
def ioOk {α : Type} [LeanRepr α] [LeanReprDec α] (a : α) (H : LeanHeap) (w : Nat) : Bool :=
  decide (IOResultOk H a (.obj w))

/-- The root is an `error` result (`IOResultError`). -/
def ioError (H : LeanHeap) (w : Nat) : Bool := decide (IOResultError H (.obj w))

/-- The root is an `ok` result of some value. -/
def ioOkAny (H : LeanHeap) (w : Nat) : Bool := decide (∃ f, IsIOResult H w true f ∧ True)

/-- The object at `w` is `some` of something satisfying `p`. -/
def someOf (p : LeanHeap → Nat → Bool) (H : LeanHeap) (w : Nat) : Bool :=
  match H w with
  | some (h, .ctor [f] []) => h.tag == 1 && p H f
  | _ => false

/-! ## The scalar ABI

The tables of `LeanObjectModelDeriveTypes.ScalarFx`, which
`fixtures/Values.lean` repeats. For entry `i` of type `t`'s table:
- the `abi ret t i` and `abi ext t i` records are its C value, returned
  by `lean_fx_ret_t` and received by `lom_fx_ext_t`;
- the fixture `abi_arg_t_i` is `some` of the value Lean received from C
  as `lean_fx_arg_t`'s argument, the C value `lean_fx_ret_t` returned for
  entry `i`;
- the fixture `abi_via_t_i` is `some` of the value Lean's code received
  from `lom_fx_ext_t`, which returned the C value of entry `i + 1`.

Each `ret` and `ext` record's `AbiVal` must be one that `LeanRepr.repr`
relates to its entry, not to any different entry of the table, not at
another constructor with the same bits, and, but for `Unit`'s records,
which are the object `lean_box(0)`, not as the tagged word `box bits`. -/
namespace Abi
open LeanObjectModelDeriveTypes LeanObjectModelDeriveTypes.ScalarFx

/-- The heap a scalar's `repr` is read in: the empty heap, at which
kim-em/lean-c-ffi-proofs reads a scalar spec (scalars read none,
`LeanRepr.HeapIndep`). -/
def H0 : LeanHeap := LeanHeap.empty

/-- The `AbiVal` of a record: its constructor, with bits that fit it. -/
def abiVal (kind : String) (bits : Nat) : Option AbiVal :=
  let fits (n : Nat) (v : AbiVal) := if bits < 2 ^ n then some v else none
  match kind with
  | "u8" => fits 8 (.u8 (UInt8.ofNat bits))
  | "u16" => fits 16 (.u16 (UInt16.ofNat bits))
  | "u32" => fits 32 (.u32 (UInt32.ofNat bits))
  | "u64" => fits 64 (.u64 (UInt64.ofNat bits))
  | "f32" => fits 32 (.f32 (UInt32.ofNat bits))
  | "f64" => fits 64 (.f64 (UInt64.ofNat bits))
  | "obj" => fits 64 (.obj bits)
  | _ => none

def kinds : List String := ["u8", "u16", "u32", "u64", "f32", "f64", "obj"]

/-- One type's table, and the checks of its entries. -/
structure Table where
  name : String
  size : Nat
  /-- Entry `i` is `repr`esented by `v`. -/
  repr : Nat → AbiVal → Bool
  /-- An entry different from entry `i` is `repr`esented by `v`. -/
  reprOther : Nat → AbiVal → Bool
  /-- The root represents `some` of entry `i`. -/
  someAt : Nat → LeanHeap → Nat → Bool
  /-- Either relation accepts `some` of an entry different from entry `i`. -/
  someOther : Nat → LeanHeap → Nat → Bool

def table {α : Type} [LeanRepr α] [LeanReprDec α] [DecidableEq α] [Inhabited α]
    (name : String) (xs : Array α) : Table where
  name
  size := xs.size
  repr i v := decide (LeanRepr.repr H0 xs[i]! v)
  reprOther i v := (List.range xs.size).any fun j =>
    !decide (xs[j]! = xs[i]!) && decide (LeanRepr.repr H0 xs[j]! v)
  someAt i := holds (some xs[i]!)
  someOther i H w := (List.range xs.size).any fun j =>
    !decide (xs[j]! = xs[i]!) && accepts (some xs[j]!) H w

def tables : List Table :=
  [table "u8" u8s, table "u16" u16s, table "u32" u32s, table "u64" u64s, table "usize" usizes,
   table "i8" i8s, table "i16" i16s, table "i32" i32s, table "i64" i64s, table "isize" isizes,
   table "float" floats, table "float32" float32s, table "bool" bools, table "char" chars,
   table "unit" units]

/-- Floats C passed by their bits (`dump.c`'s `abi_f64_in`, `abi_f32_in`):
NaNs with payloads, and -0.0. The `abi in` records are the bits of each
argument C passed, which must be its vector's and `repr`esent its value;
the fixture `abi_bits_T_BITS` is Lean's box of what it received, which
must hold that value (any NaN encoding being the NaN). -/
def f64In : List Nat :=
  [0x7ff4000000000001, 0xfff8000000000001, 0x7fffffffffffffff, 0xffffffffffffffff, 0x8000000000000000]
def f32In : List Nat := [0x7fa00001, 0xffc00001, 0x7fffffff, 0xffffffff, 0x80000000]
/-- The value each vector stands for, given apart from the vector's own
bits: the canonical NaN for the NaNs, -0.0 for the last. -/
def f64Want : List Nat :=
  [0x7ff8000000000000, 0x7ff8000000000000, 0x7ff8000000000000, 0x7ff8000000000000, 0x8000000000000000]
def f32Want : List Nat := [0x7fc00000, 0x7fc00000, 0x7fc00000, 0x7fc00000, 0x80000000]

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The `AllScalars` values that differ from `scalarsAt i` in exactly one
field, each field in turn, to another entry of its table. -/
def scalarsOff (i : Nat) : List AllScalars :=
  let x := scalarsAt i
  let k := i + 1
  let pick {α : Type} [Inhabited α] [DecidableEq α] (xs : Array α) (cur : α) : List α :=
    (List.range xs.size).filterMap fun j =>
      let y := xs[(k + j) % xs.size]!
      if y = cur then none else some y
  let first {α : Type} [Inhabited α] [DecidableEq α] (xs : Array α) (cur : α) : List α :=
    (pick xs cur).take 1
  (first u8s x.u8).map ({ x with u8 := · }) ++ (first u16s x.u16).map ({ x with u16 := · }) ++
  (first u32s x.u32).map ({ x with u32 := · }) ++ (first u64s x.u64).map ({ x with u64 := · }) ++
  (first usizes x.usize).map ({ x with usize := · }) ++ (first i8s x.i8).map ({ x with i8 := · }) ++
  (first i16s x.i16).map ({ x with i16 := · }) ++ (first i32s x.i32).map ({ x with i32 := · }) ++
  (first i64s x.i64).map ({ x with i64 := · }) ++
  (first isizes x.isize).map ({ x with isize := · }) ++
  (first floats x.float).map ({ x with float := · }) ++
  (first float32s x.float32).map ({ x with float32 := · }) ++
  (first bools x.bool).map ({ x with bool := · }) ++ (first chars x.char).map ({ x with char := · })

/-- The scalar ABI fixtures, as `expected`'s entries. -/
def expected : List (String × (LeanHeap → Nat → Bool) × (LeanHeap → Nat → Bool)) :=
  (tables.flatMap fun t => (List.range t.size).flatMap fun i =>
    let j := (i + 1) % t.size
    [(s!"abi_arg_{t.name}_{hex i}", t.someAt i, t.someOther i),
     (s!"abi_via_{t.name}_{hex i}", t.someAt j, t.someOther j)]) ++
  ((f64In.zip f64Want).map fun (b, x) => (s!"abi_bits_float_{hex b}", holds (some (Float.ofBits (UInt64.ofNat x))),
    fun H w => [0, 0x3ff0000000000000, 0x7ff0000000000000, 0xfff0000000000000].any fun y =>
      y != x && accepts (some (Float.ofBits (UInt64.ofNat y))) H w)) ++
  ((f32In.zip f32Want).map fun (b, x) => (s!"abi_bits_float32_{hex b}", holds (some (Float32.ofBits (UInt32.ofNat x))),
    fun H w => [0, 0x3f800000, 0x7f800000, 0xff800000].any fun y =>
      y != x && accepts (some (Float32.ofBits (UInt32.ofNat y))) H w)) ++
  ((List.range scalarsCount).map fun i =>
    (s!"abi_scalars_{hex i}", holds (scalarsAt i), holdsAny (scalarsOff i)))

/-- The checks of the `abi` records: each table's entries are each
recorded exactly once per direction, and each record's value is its
entry's. Returns the failures. -/
def check (recs : List AbiRec) : List String := Id.run do
  let mut bad := []
  for r in recs do
    unless ["ret", "ext", "in"].contains r.dir do bad := bad ++ [s!"unknown direction {r.dir}"]
    unless tables.any (·.name == r.ty) do bad := bad ++ [s!"unknown type {r.ty}"]
    if r.dir == "in" && !["float", "float32"].contains r.ty then
      bad := bad ++ [s!"in {r.ty} {r.index}: C passes only floats by their bits"]
  for t in tables do
    for dir in ["ret", "ext"] do
      let rs := recs.filter fun r => r.ty == t.name && r.dir == dir
      unless (rs.map (·.index)).mergeSort == List.range t.size do
        bad := bad ++ [s!"{dir} {t.name}: entries {rs.map (·.index)}, not 0 to {t.size - 1}"]
      for r in rs do
        let some v := abiVal r.kind r.bits
          | bad := bad ++ [s!"{dir} {t.name} {r.index}: no AbiVal {r.kind} of {hex r.bits}"]; continue
        unless r.index < t.size && t.repr r.index v do
          bad := bad ++ [s!"{dir} {t.name} {r.index}: {repr v} does not represent its entry"]
        if t.reprOther r.index v then
          bad := bad ++ [s!"{dir} {t.name} {r.index}: {repr v} also represents another entry"]
        for k in kinds do
          if k != r.kind then
            if let some v' := abiVal k r.bits then
              if t.repr r.index v' then
                bad := bad ++ [s!"{dir} {t.name} {r.index}: also represented at kind {k}"]
        -- nor as the object word of its box, were it a tagged scalar
        if r.kind != "obj" && t.repr r.index (.obj (box r.bits)) then
          bad := bad ++ [s!"{dir} {t.name} {r.index}: also represented by the word {hex (box r.bits)}"]
  -- A float Lean's code returned or passed that is not a NaN has the bits
  -- of its literal vector (`floatBits`, `float32Bits`), so that a
  -- conversion that lost a boundary case on both sides shows.
  for (ty, vec, nan) in [("float", floatBits.toList.map (·.toNat),
        fun b : Nat => b / 2 ^ 52 % 2 ^ 11 == 2 ^ 11 - 1 && b % 2 ^ 52 != 0),
      ("float32", float32Bits.toList.map (·.toNat),
        fun b : Nat => b / 2 ^ 23 % 2 ^ 8 == 2 ^ 8 - 1 && b % 2 ^ 23 != 0)] do
    for r in recs.filter fun r => r.ty == ty && (r.dir == "ret" || r.dir == "ext") do
      match vec[r.index]? with
      | some b => unless nan b || r.bits == b do
          bad := bad ++ [s!"{r.dir} {ty} {r.index}: bits {hex r.bits}, not its vector's {hex b}"]
      | none => pure ()
  -- The floats C passed by their bits: the bits of each argument are
  -- its test vector's, at the float kinds, and `repr`esent its value.
  -- Each represents its expected value, and no other value of its table.
  let floatIn : List (String × String × List Nat × (Nat → AbiVal → Bool)) :=
    [("float", "f64", f64In, fun i v =>
        let x := Float.ofBits (UInt64.ofNat f64Want[i]!)
        decide (LeanRepr.repr H0 x v) && !floats.any fun y => !decide (y = x) && decide (LeanRepr.repr H0 y v)),
     ("float32", "f32", f32In, fun i v =>
        let x := Float32.ofBits (UInt32.ofNat f32Want[i]!)
        decide (LeanRepr.repr H0 x v) && !float32s.any fun y => !decide (y = x) && decide (LeanRepr.repr H0 y v))]
  for (ty, kind, vecs, ok) in floatIn do
    let rs := recs.filter fun r => r.dir == "in" && r.ty == ty
    unless (rs.map (·.index)).mergeSort == List.range vecs.length do
      bad := bad ++ [s!"in {ty}: entries {rs.map (·.index)}, not 0 to {vecs.length - 1}"]
    for r in rs do
      unless r.kind == kind && vecs[r.index]? == some r.bits do
        bad := bad ++ [s!"in {ty} {r.index}: C passed {r.kind} {hex r.bits}, not its test vector"]
      match abiVal r.kind r.bits with
      | some v =>
        unless ok r.index v do
          bad := bad ++ [s!"in {ty} {r.index}: {repr v} does not represent its value alone"]
      | none => bad := bad ++ [s!"in {ty} {r.index}: no AbiVal {r.kind} of {hex r.bits}"]
  return bad

end Abi

/-! `IO.Error` values (`LeanObjectModel.Repr.IOError`): each fixture's
expected value is a constructor of `IO.Error` at some arguments, and the
values that must not be represented are every constructor at the same
arguments and at selected neighbouring arguments, each with one field
changed (the filename, to another or to `none`; the code, in each of its
four bytes; the details), other than the expected value itself. -/
namespace IOErr

deriving instance BEq for IO.Error

/-- Every constructor of `IO.Error`, in index order, at a filename `f` (a
`String` filename is `f.getD ""`), code `c` and details `d`. -/
def ctors (f : Option String) (c : UInt32) (d : String) : List IO.Error :=
  [.alreadyExists f c d, .otherError c d, .resourceBusy c d, .resourceVanished c d,
   .unsupportedOperation c d, .hardwareFault c d, .unsatisfiedConstraints c d,
   .illegalOperation c d, .protocolError c d, .timeExpired c d, .interrupted (f.getD "") c d,
   .noFileOrDirectory (f.getD "") c d, .invalidArgument f c d, .permissionDenied f c d,
   .resourceExhausted f c d, .inappropriateType f c d, .noSuchThing f c d, .unexpectedEof,
   .userError d]

/-- The constructor of index `k` at those arguments. -/
def at' (k : Nat) (f : Option String) (c : UInt32) (d : String) : IO.Error := (ctors f c d)[k]!

/-- What `at' k f c d` must not be confused with. -/
def near (k : Nat) (f : Option String) (c : UInt32) (d : String) : List IO.Error :=
  let alt := match f with | some s => [some (s ++ "x"), none] | none => [some "x"]
  -- the code changed in each of its four bytes
  let args := (f, c, d) :: (alt.map (·, c, d)) ++
    [(f, c + 1, d), (f, c ^^^ 0x00000100, d), (f, c ^^^ 0x00010000, d), (f, c ^^^ 0x01000000, d),
     (f, c, d ++ "x")]
  (args.flatMap fun (f, c, d) => ctors f c d).filter (· != at' k f c d)

/-- The root is the `IO.Error` `at' k f c d`. -/
def err (k : Nat) (f : Option String) (c : UInt32) (d : String) :
    String × (LeanHeap → Nat → Bool) × (LeanHeap → Nat → Bool) :=
  ("", holds (at' k f c d), holdsAny (near k f c d))

def named (n : String) (e : String × (LeanHeap → Nat → Bool) × (LeanHeap → Nat → Bool)) :=
  (n, e.2)

def missing : IO.Error := .noFileOrDirectory "lom-missing/x" 2 "no such file or directory"

/-- `lean_fx_io_errs 5` (Values.lean), as constructor indices and arguments. -/
def lean5Args : List (Nat × Option String × UInt32 × String) :=
  [(0, some "5", 5, "d"), (2, none, 6, "5"), (11, some "5", 7, "d"), (18, none, 0, "5"), (17, none, 0, "")]

def lean5 : List IO.Error := lean5Args.map fun (k, f, c, d) => at' k f c d

/-- The list with one element replaced by one of its neighbours. -/
def lean5Near : List (List IO.Error) :=
  lean5Args.zipIdx.flatMap fun ((k, f, c, d), i) => (near k f c d).map (lean5.set i ·)

def expected : List (String × (LeanHeap → Nat → Bool) × (LeanHeap → Nat → Bool)) :=
  -- dump.c's `files` and `codes`, codes 0x1a2b3c40 + i, filename "f", details "d"
  ([("already_exists_file", 0), ("inappropriate_type_file", 15), ("interrupted", 10),
    ("invalid_argument_file", 12), ("no_file_or_directory", 11), ("no_such_thing_file", 16),
    ("permission_denied_file", 13), ("resource_exhausted_file", 14)].zipIdx.map
    fun ((n, k), i) => named s!"ioerr_{n}" (err k (some "f") (0x1a2b3c40 + i.toUInt32) "d")) ++
  ([("already_exists", 0), ("hardware_fault", 5), ("illegal_operation", 7),
    ("inappropriate_type", 15), ("invalid_argument", 12), ("no_such_thing", 16), ("other_error", 1),
    ("permission_denied", 13), ("protocol_error", 8), ("resource_busy", 2),
    ("resource_exhausted", 14), ("resource_vanished", 3), ("time_expired", 9),
    ("unsatisfied_constraints", 6), ("unsupported_operation", 4)].zipIdx.map
    fun ((n, k), i) => named s!"ioerr_{n}" (err k none (0x1a2b3c40 + i.toUInt32) "d")) ++
  [named "ioerr_user" (err 18 none 0 "boom"), named "ioerr_eof" (err 17 none 0 ""),
   -- `lean_decode_io_error`: the POSIX code, and libuv's `uv_strerror` text
   named "ioerr_dec_enoent" (err 11 (some "f") 2 "no such file or directory"),
   named "ioerr_dec_eacces" (err 13 none 13 "permission denied"),
   named "ioerr_dec_eexist" (err 0 (some "f") 17 "file already exists"),
   named "ioerr_dec_eintr" (err 10 none 4 "interrupted system call"),
   named "ioerr_dec_eio" (err 5 none 5 "i/o error"),
   named "ioerr_dec_ebusy" (err 2 none 16 "resource busy or locked"),
   named "ioerr_dec_unknown" (err 1 none 4000 "Unknown system error -4000"),
   ("ioerr_lean", holds lean5, holdsAny lean5Near),
   -- a failed `IO` action's error result: its payload is the `IO.Error`
   ("ioerr_missing", fun H w => eio (.error missing : Except IO.Error Unit) H w && ioError H w,
    fun H w => ioOkAny H w || (near 11 (some "lom-missing/x") 2
      "no such file or directory").any fun e => eio (.error e : Except IO.Error Unit) H w)]

end IOErr

/-- Each fixture's expected value, and a different value it must not
represent. -/
def expected : List (String × (LeanHeap → Nat → Bool) × (LeanHeap → Nat → Bool)) := [
  ("ba_empty", holds ByteArray.empty, holds (ByteArray.mk #[0])),
  ("ba_bytes", holds (ByteArray.mk #[0, 1, 255, 128]), holds (ByteArray.mk #[0, 1, 255, 129])),
  ("fa", holds (FloatArray.mk #[Float.ofBits 0x3ff8000000000000, Float.ofBits 0x8000000000000000,
      Float.ofBits 0x7ff8000000000001, Float.ofBits 0xfff0000000000000]),
    holds (FloatArray.mk #[Float.ofBits 0x3ff8000000000000])),
  ("str_empty", holds "", holds " "),
  ("str_ascii", holds "hello", holds "hellp"),
  ("str_utf8", holds "héllo €𝄞", holds "hello €𝄞"),
  ("arr_u8", holds #[(1 : UInt8), 2, 255], holds #[(1 : UInt8), 2, 254]),
  ("arr_u64", holds #[(0 : UInt64), 0xffffffffffffffff], holds #[(0 : UInt64), 0xfffffffffffffffe]),
  ("arr_float", holds #[Float.ofBits 0x4004000000000000], holds #[Float.ofBits 0x4004000000000001]),
  ("arr_str", holds #["a", "bc"], holds #["a", "b"]),
  ("arr_shared", holds #["shared", "shared"], holds #["shared"]),
  ("arr_empty", holds (#[] : Array Nat), holds #[(0 : Nat)]),
  ("nat_42", holds (42 : Nat), holds (43 : Nat)),
  ("nat_max_small", holds (2 ^ 63 - 1 : Nat), holds (2 ^ 63 - 1 + 2 ^ 64 : Nat)),
  ("int_neg5", holds (-5 : Int), holds (5 : Int)),
  ("int_min", holds (-2 ^ 31 : Int), holds (2 ^ 31 : Int)),
  ("int_max", holds (2 ^ 31 - 1 : Int), holds (-2 ^ 31 - 1 : Int)),
  ("opt_none", holds (none : Option Nat), holds (some 0 : Option Nat)),
  ("opt_some_nat", holds (some 7 : Option Nat), holds (none : Option Nat)),
  ("opt_some_str", holds (some "x"), holds (some "y")),
  ("opt_some_u64", holds (some (0xdeadbeefcafebabe : UInt64)), holds (some (0xdeadbeefcafebabf : UInt64))),
  ("opt_some_negzero", holds (some (Float.ofBits 0x8000000000000000)), holds (some (Float.ofBits 0))),
  ("opt_some_f32", holds (some (Float32.ofBits 0x3fa00000)), holds (some (Float32.ofBits 0x3fa00001))),
  ("opt_some_usize", holds (some (77 : USize)), holds (some (78 : USize))),
  ("opt_some_bool", holds (some true), holds (some false)),
  ("opt_some_char", holds (some 'é'), holds (some 'e')),
  ("opt_some_unit", holds (some ()), holds (none : Option Unit)),
  ("opt_some_i8", holds (some (-3 : Int8)), holds (some (3 : Int8))),
  ("prod", holds ((3 : Nat), "x"), holds ((3 : Nat), "y")),
  ("sum_inl", holds (Sum.inl 1 : Nat ⊕ String), holds (Sum.inr "1" : Nat ⊕ String)),
  ("sum_inr", holds (Sum.inr "r" : Nat ⊕ String), holds (Sum.inl 0 : Nat ⊕ String)),
  ("except_error", holds (Except.error "e" : Except String Nat), holds (Except.ok 0 : Except String Nat)),
  ("except_ok", holds (Except.ok 9 : Except String Nat), holds (Except.ok 8 : Except String Nat)),
  ("list_nil", holds ([] : List Nat), holds [(0 : Nat)]),
  ("list_123", holds [(1 : Nat), 2, 3], holds [(1 : Nat), 2]),
  ("mt_opt_str", holds (some "mt"), holds (some "m")),
  ("persistent_arr", holds #["p"], holds #["q"]),
  -- closures and thunks
  ("closure_c", closureAt fun _ ar fs H => ar == 3 && fs.length == 2 && fs[0]! == box 4 && holds "cap" H fs[1]!,
    closureAt fun _ ar fs _ => ar != 3 || fs.length == 1),
  ("closure_lean", someOf (closureAt fun _ ar fs _ => ar == 2 && fs == [box 5]),
    someOf (closureAt fun _ ar fs _ => ar != 2 || fs == [box 4])),
  ("thunk_lean", sealedAt .thunk fun H fs => match fs with
      | [0, c] => closureAt (fun _ ar fs _ => ar == 2 && fs == [box 6]) H c
      | _ => false,
    sealedAt .thunk fun _ fs => fs.head? != some 0),
  ("thunk_forced", sealedAt .thunk fun _ fs => fs == [box 8, 0],
    sealedAt .thunk fun _ fs => fs == [box 7, 0]),
  -- completed tasks
  ("task_pure", sealedAt .task fun H fs => fs.length == 1 && holds "t" H fs[0]!,
    sealedAt .task fun H fs => fs.length == 1 && holds "s" H fs[0]!),
  ("lean_task", sealedAt .task fun _ fs => fs == [box 6], sealedAt .task fun _ fs => fs == [box 5]),
  -- run by a worker: its recorded `m_cs_sz` is 0
  ("task_spawned", fun H w => match H w with
      | some (h, .sealed .task _ [v]) => h.csSz == 0 && holds "sp" H v
      | _ => false,
    sealedAt .task fun H fs => fs.length == 1 && holds "s" H fs[0]!),
  -- big numbers (`ByteArray`s of their `BigNat`), built by the runtime
  -- and by Lean's code
  ("nat_big_u64", holds (2 ^ 64 - 1 : Nat), holds (2 ^ 64 - 2 : Nat)),
  ("nat_big_usize", holds (2 ^ 63 : Nat), holds (2 ^ 63 + 1 : Nat)),
  ("nat_big_cstr", holds (2 ^ 100 : Nat), holds (2 ^ 100 + 2 ^ 64 : Nat)),
  ("nat_big_add", holds (2 ^ 64 : Nat), holds (0 : Nat)),
  ("nat_big_mul", holds ((2 ^ 64 - 1) ^ 2 : Nat), holds ((2 ^ 64 - 1) ^ 2 + 1 : Nat)),
  ("int_big_neg", holds (-2 ^ 63 : Int), holds (2 ^ 63 : Int)),
  ("int_big_pos", holds (2 ^ 63 - 1 : Int), holds (-(2 ^ 63 - 1) : Int)),
  ("int_big_2p31", holds (2 ^ 31 : Int), holds (2 ^ 31 : Nat)),
  ("int_big_mul", holds (-2 ^ 63 * (2 ^ 63 - 1) : Int), holds (2 ^ 63 * (2 ^ 63 - 1) : Int)),
  ("opt_some_bignat", holds (some (2 ^ 64 - 1 : Nat)), holds (some (2 ^ 63 - 1 : Nat))),
  ("arr_bignat", holds #[(2 ^ 128 + 1 : Nat), 3, 2 ^ 128 + 1], holds #[(2 ^ 128 + 1 : Nat), 3, 2 ^ 128]),
  ("mt_bignat", holds (some (2 ^ 64 - 1 : Nat)), holds (some (2 ^ 64 : Nat))),
  ("lean_bignat", holds (2 ^ 100 + 5 : Nat), holds (2 ^ 100 + 4 : Nat)),
  ("lean_bigint", holds (-2 ^ 70 - 5 : Int), holds (2 ^ 70 + 5 : Int)),
  ("lean_bignat_list", holds [(2 ^ 64 : Nat), 3, 2 ^ 128], holds [(2 ^ 64 : Nat), 3, 2 ^ 128 + 1]),
  ("cmp_bignat", holds (2 ^ 100 + 5 : Nat), holds (2 ^ 100 + 6 : Nat)),
  ("cmp_bigint", holds (-2 ^ 70 - 5 : Int), holds (-2 ^ 70 - 6 : Int)),
  ("cmp_bignat_list", holds [(2 ^ 64 : Nat), 3, 2 ^ 128], holds [(2 ^ 64 : Nat), 3]),
  -- every scalar type, boxed by Lean's code
  ("lean_u16", holds (some (65535 : UInt16)), holds (some (65534 : UInt16))),
  ("lean_u32", holds (some (0xffffffff : UInt32)), holds (some (0xfffffffe : UInt32))),
  ("lean_i8", holds (some (-125 : Int8)), holds (some (125 : Int8))),
  ("lean_i16", holds (some (-32765 : Int16)), holds (some (32765 : Int16))),
  ("lean_i32", holds (some (-2147483645 : Int32)), holds (some (2147483645 : Int32))),
  ("lean_i64", holds (some (-9223372036854775805 : Int64)), holds (some (9223372036854775805 : Int64))),
  ("lean_isize", holds (some (-15 : ISize)), holds (some (15 : ISize))),
  ("lean_usize", holds (some (0xffffffffffffffff : USize)), holds (some (0x7fffffffffffffff : USize))),
  ("lean_f32", holds (some (Float32.ofBits 0x3fa00000)), holds (some (Float32.ofBits 0x3fa00001))),
  ("lean_char", holds (some (Char.ofNat 0x1d11f)), holds (some (Char.ofNat 0x1d11e))),
  ("lean_bool", holds (some true), holds (some false)),
  -- object fields and scalar bytes together
  ("ctor_mixed", fun H w => match H w with
      | some (h, .ctor [f, g] sc) => h.tag == 0 && f == box 1 && holds "m" H g &&
          sc == [8, 7, 6, 5, 4, 3, 2, 1, 0x0d, 0x0c, 0x0b, 0x0a]
      | _ => false,
    fun H w => match H w with
      | some (_, .ctor [_, _] sc) => sc.take 8 == [1, 2, 3, 4, 5, 6, 7, 8]
      | _ => false),
  -- linearly marked arrays
  ("ba_linear", holds (ByteArray.mk #[0, 1, 255, 128]), holds (ByteArray.mk #[0, 1, 255])),
  ("arr_linear", holds #[(3 : Nat)], holds #[(4 : Nat)]),
  ("str_linear", holds "lin", holds "lim"),
  -- refs
  ("ref_full", sealedAt .ref fun _ fs => fs == [box 3], sealedAt .ref fun _ fs => fs == [0]),
  ("ref_taken", sealedAt .ref fun _ fs => fs == [0], sealedAt .ref fun _ fs => fs != [0]),
  -- a constructor allocated by mi_malloc
  ("ctor_large", ctorBytes ((List.range 1023).map fun i => (i % 251).toUInt8) 1032,
    ctorBytes ((List.range 1023).map fun i => (i % 250).toUInt8) 1032),
  -- the initialized runtime's word size (the target-platform row)
  ("num_bits", holds (64 : Nat), holds (32 : Nat)),
  -- Lean's closed terms (static objects)
  ("lean_opt_str", holds (some "lit"), holds (some "lis")),
  ("lean_list_lit", holds [(5 : Nat), 6, 7], holds [(5 : Nat), 6]),
  ("lean_prod_lit", holds ((3 : Nat), "x"), holds ((4 : Nat), "x")),
  ("lean_sum_lit", holds [(.inl 1 : Nat ⊕ String), .inr "r"], holds [(.inr "1" : Nat ⊕ String), .inr "r"]),
  ("lean_except_lit", holds [(.error "e" : Except String Nat), .ok 9],
    holds [(.ok 0 : Except String Nat), .ok 9]),
  ("lean_arr_lit", holds #["a", "bc"], holds #["a", "b"]),
  ("lean_u64_lit", holds (some (0xdeadbeefcafebabe : UInt64)), holds (some (0xdeadbeefcafebabf : UInt64))),
  -- values Lean's compiled code builds
  ("lean_list", holds [(0 : Nat), 1, 2, 3], holds [(0 : Nat), 1, 2]),
  ("lean_opt", holds (some ((12 : Nat), "12")), holds (some ((12 : Nat), "13"))),
  ("lean_u64", holds (some (15 : UInt64)), holds (some (16 : UInt64))),
  ("lean_float", holds (some (Float.ofBits 0x3fe8000000000000)), holds (some (Float.ofBits 0x3fe8000000000001))),
  ("lean_bytes", holds (ByteArray.mk #[0, 1, 2, 3, 4]), holds (ByteArray.mk #[0, 1, 2, 3])),
  ("lean_str", holds "ééé", holds "éé"),
  ("lean_arr", holds #[(.ok 0 : Except String Nat), .error "1", .ok 2],
    holds #[(.ok 0 : Except String Nat), .ok 1, .ok 2]),
  -- read back from compacted regions
  ("cmp_opt", holds (some ((12 : Nat), "12")), holds (some ((12 : Nat), "13"))),
  ("cmp_list", holds [(0 : Nat), 1, 2], holds [(0 : Nat), 1]),
  ("cmp_arr", holds #[(.ok 0 : Except String Nat), .error "1", .ok 2],
    holds #[(.ok 0 : Except String Nat), .error "2", .ok 2]),
  ("cmp_bytes", holds (ByteArray.mk #[0, 1, 2, 3, 4]), holds (ByteArray.mk #[0, 1, 2, 3, 5])),
  ("cmp_str", holds "ééé", holds "eee"),
  ("cmp_u64", holds (some (15 : UInt64)), holds (some (14 : UInt64))),
  ("cmp_float", holds (some (Float.ofBits 0x3fe8000000000000)), holds (some (Float.ofBits 0))),
  ("cmp_lit", holds [(.inl 1 : Nat ⊕ String), .inr "r"], holds [(.inl 1 : Nat ⊕ String), .inr "s"]),
  -- derived representations (`deriving LeanRepr`), built by Lean's code
  ("derived_rec", holds Derived.rec5, holdsAny Derived.rec5Off),
  ("derived_shapes", holds Derived.shapes5, holdsAny Derived.shapes5Off),
  ("derived_shape_lit", holds Derived.lit0, holdsAny Derived.litOff),
  ("derived_colors", holds [LeanObjectModelDeriveTypes.Color.green, .blue], holdsAny Derived.colors5Off),
  -- an enumeration returned unboxed (`uint8_t`), boxed by the dumper
  ("derived_color", fun H w => decide (LeanRepr.boxed H LeanObjectModelDeriveTypes.Color.blue w) &&
      decide (LeanRepr.repr H LeanObjectModelDeriveTypes.Color.blue (.u8 (UInt8.ofNat (unbox w)))),
    fun H w => [LeanObjectModelDeriveTypes.Color.red, .green].any fun c =>
      decide (LeanRepr.boxed H c w) || decide (LeanRepr.repr H c (.u8 (UInt8.ofNat (unbox w))))),
  ("derived_meters", holds (some (Derived.meters 5000 (by decide))),
    accepts (some (Derived.meters 5001 (by decide)))),
  ("derived_tree", holds Derived.tree5, holdsAny Derived.tree5Off),
  -- a single-field structure returned as a `uint64_t`, which the dumper
  -- boxed: its `repr` is that `uint64_t` (read back from the box), not an
  -- object; a different value is rejected by `boxed` and by `repr` alike
  ("derived_meters_raw", fun H w => match rawU64 H w with
      | some r => decide (LeanRepr.boxed H (Derived.meters 5000 (by decide)) w) &&
          decide (LeanRepr.repr H (Derived.meters 5000 (by decide)) (.u64 (UInt64.ofNat r))) &&
          !decide (LeanRepr.repr H (Derived.meters 5000 (by decide)) (.obj w))
      | none => false,
    fun H w => match rawU64 H w with
      | some r => decide (LeanRepr.boxed H (Derived.meters 5001 (by decide)) w) ||
          decide (LeanRepr.repr H (Derived.meters 5001 (by decide)) (.u64 (UInt64.ofNat r)))
      | none => true),
  ("cmp_tree", holds Derived.tree5, holdsAny Derived.tree5Off),
  ("cmp_shapes", holds Derived.shapes5, holdsAny Derived.shapes5Off),
  -- `BaseIO` results: the value's own representation, scalars returned
  -- as their C type (boxed by the dumper) and objects directly, not in a
  -- result object
  ("io_base_usize", baseIOScalar (42 : USize) .u64, baseIOScalarAccepts (41 : USize) .u64),
  ("io_base_u64", baseIOScalar (35 : UInt64) .u64, baseIOScalarAccepts (36 : UInt64) .u64),
  ("io_base_opt", fun H w => decide (BaseIOResult H (some 6 : Option Nat) (.obj w)) &&
      holds (some 6 : Option Nat) H w,
    fun H w => decide (BaseIOResult H (some 5 : Option Nat) (.obj w)) ||
      ioOk (some 6 : Option Nat) H w || ioOkAny H w),
  -- `EIO` and `IO` results: tag 0 `ok`, tag 1 `error`, one field; never
  -- the `Except` of the same outcome, whose tags are the other way round
  ("io_eio_ok", fun H w => eio (.ok (some 5) : Except String (Option Nat)) H w &&
      ioOk (some 5 : Option Nat) H w && !ioError H w,
    fun H w => eio (.ok (some 4) : Except String (Option Nat)) H w ||
      eio (.error "zero" : Except String (Option Nat)) H w ||
      accepts (.ok (some 5) : Except String (Option Nat)) H w ||
      -- the same payload at the other tag
      eio (.error (some 5) : Except (Option Nat) (Option Nat)) H w ||
      decide (BaseIOResult H (some 5 : Option Nat) (.obj w))),
  ("io_eio_error", fun H w => eio (.error "zero" : Except String (Option Nat)) H w && ioError H w,
    fun H w => eio (.error "zerp" : Except String (Option Nat)) H w || ioOkAny H w ||
      eio (.ok "zero" : Except String String) H w ||
      accepts (.error "zero" : Except String (Option Nat)) H w),
  ("io_ok", fun H w => ioOk (15 : UInt64) H w && !ioError H w,
    fun H w => ioOk (16 : UInt64) H w || ioError H w),
  ("io_error", fun H w => ioError H w && !ioOkAny H w &&
      eio (.error (IO.userError "zero") : Except IO.Error UInt64) H w,
    fun H w => ioOkAny H w || (IOErr.near 18 none 0 "zero").any fun e =>
      eio (.error e : Except IO.Error UInt64) H w),
  ("io_noarg", ioOk "io", fun H w => ioOk "oi" H w || ioError H w),
  ("io_mk_ok", fun H w => ioOk (7 : Nat) H w && eio (.ok 7 : Except String Nat) H w,
    fun H w => ioOk (8 : Nat) H w || ioError H w),
  ("io_mk_error", eio (.error "e" : Except String Nat),
    fun H w => eio (.error "f" : Except String Nat) H w || ioOkAny H w)
]

/-- The byte checks of sealed objects: with the decoded object fixed,
changing one byte of a capture count or of a slot in the reader must
make `ObjAt` fail. Returns the failures. -/
def sealedMutations (fs : List Fixture) : List String := Id.run do
  let mut bad := []
  for (name, offs) in [("closure_c", [8, 16, 18, 24, 32]), ("closure_lean", [8, 16, 18, 24]),
      ("task_pure", [8, 16]),
      ("thunk_lean", [8, 16]), ("thunk_forced", [8, 16])] do
    let some f := fs.find? (·.name == name) | bad := bad ++ [s!"{name}: missing"]; continue
    let rd := reader f.objs
    let isSealed (o : DObj) : Bool :=
      [Layout.tagClosure, Layout.tagThunk, Layout.tagTask].any fun t =>
        o.bytes[7]? == some (some (UInt8.ofNat t))
    let some o := f.objs.find? isSealed
      | bad := bad ++ [s!"{name}: no sealed object"]; continue
    let some obj := decode o | bad := bad ++ [s!"{name}: cannot decode"]; continue
    unless decide (ObjAt A rd o.addr obj) do bad := bad ++ [s!"{name}: not ObjAt"]; continue
    for off in offs do
      let rd' : ByteReader := fun a => if a = o.addr + off then (rd a).map (· ^^^ 2) else rd a
      if decide (ObjAt A rd' o.addr obj) then
        bad := bad ++ [s!"{name}: a change at offset {off} was not rejected"]
  return bad

/-- Heaps whose objects are each `ObjAt` their bytes but which are not
`Encodes`d: one with a reference to a missing object, one with
overlapping objects. Returns the failures. -/
def heapMutations (fs : List Fixture) : List String := Id.run do
  let mut bad := []
  match fs.find? (·.name == "list_123") with
  | some f =>
    if (checkObjs "missing" f.objs.dropLast).toBool then
      bad := bad ++ ["a heap with a missing reference target was accepted"]
  | none => bad := bad ++ ["list_123: missing"]
  -- A constructor at 0x1000 whose one field, a tagged scalar, is the
  -- header of an empty constructor at 0x1008.
  let inner := hdrBytes ⟨1, 8, 0, 0⟩
  let outer := hdrBytes ⟨1, 16, 1, 0⟩ ++ inner
  let objs := [(⟨0x1000, 16, 0, (outer.map some).toArray⟩ : DObj), ⟨0x1008, 8, 0, (inner.map some).toArray⟩]
  if (checkObjs "overlap" objs).toBool then
    bad := bad ++ ["a heap with overlapping objects was accepted"]
  return bad

/-- The function pointers of closures this dumper built: each must be
the dumped address of the C function it was built from. -/
def fnChecks (d : Dump) : List String := Id.run do
  let mut bad := []
  for (name, fn) in [("closure_c", "lean_fx_list")] do
    let some f := d.fixtures.find? (·.name == name) | bad := bad ++ [s!"{name}: missing"]; continue
    let some a := d.fns.lookup fn | bad := bad ++ [s!"{fn}: no address dumped"]; continue
    match checkHeap f with
    | .ok H =>
      unless closureAt (fun fn' _ _ _ => fn' == a) H f.root do
        bad := bad ++ [s!"{name}: m_fun is not {fn}"]
    | .error e => bad := bad ++ [e]
  return bad

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: fixturecheck DUMP"; return 2
  let d ← match parse (← IO.FS.readFile path) with
    | .ok d => pure d
    | .error e => IO.eprintln s!"fixturecheck: {e}"; return 1
  let fs := d.fixtures
  let mut bad := 0
  let expected := expected ++ Abi.expected ++ IOErr.expected
  for e in fnChecks d do
    IO.eprintln s!"fixturecheck: closure function: {e}"; bad := bad + 1
  for (name, good, wrong) in expected do
    let some f := fs.find? (·.name == name)
      | IO.eprintln s!"fixturecheck: no fixture {name} in the dump"; bad := bad + 1; continue
    match checkHeap f with
    | .error e => IO.eprintln s!"fixturecheck: {e}"; bad := bad + 1
    | .ok H =>
      unless good H f.root do
        IO.eprintln s!"fixturecheck: {name} does not represent its expected value"; bad := bad + 1
      if wrong H f.root then
        IO.eprintln s!"fixturecheck: {name} also represents a different value"; bad := bad + 1
  for f in fs do
    unless expected.any (·.1 == f.name) do
      IO.eprintln s!"fixturecheck: fixture {f.name} has no expected value"; bad := bad + 1
  for e in heapMutations fs do
    IO.eprintln s!"fixturecheck: heap self-test: {e}"; bad := bad + 1
  for e in sealedMutations fs do
    IO.eprintln s!"fixturecheck: sealed-object self-test: {e}"; bad := bad + 1
  for e in Abi.check d.abis do
    IO.eprintln s!"fixturecheck: scalar ABI: {e}"; bad := bad + 1
  IO.println s!"fixturecheck: {expected.length} fixtures, {fs.foldl (· + ·.objs.length) 0} objects, \
    {d.abis.length} scalar ABI records, {bad} failures"
  return if bad == 0 then 0 else 1
