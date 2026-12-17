/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
Values for the fixture dumper (`dump.c`) that Lean's own compiler lays
out: closed terms, which the pinned compiler emits as static,
image-resident objects (`m_rc = 0`), and values built at run time by
compiled code. `scripts/fixtures.sh` compiles this file with `lean -c`.
Each export takes an argument so that it stays a function.
-/

@[export lean_fx_opt_str] def optStr (_ : Unit) : Option String := some "lit"
@[export lean_fx_list_lit] def listLit (_ : Unit) : List Nat := [5, 6, 7]
@[export lean_fx_prod_lit] def prodLit (_ : Unit) : Nat × String := (3, "x")
@[export lean_fx_sum_lit] def sumLit (_ : Unit) : List (Nat ⊕ String) := [.inl 1, .inr "r"]
@[export lean_fx_except_lit] def exceptLit (_ : Unit) : List (Except String Nat) :=
  [.error "e", .ok 9]
@[export lean_fx_arr_lit] def arrLit (_ : Unit) : Array String := #["a", "bc"]
@[export lean_fx_u64_lit] def u64Lit (_ : Unit) : Option UInt64 := some 0xdeadbeefcafebabe

@[export lean_fx_list] def mkList (n : Nat) : List Nat := List.range n
@[export lean_fx_opt] def mkOpt (n : Nat) : Option (Nat × String) := some (n, toString n)
@[export lean_fx_u64] def mkU64 (n : Nat) : Option UInt64 := some (n.toUInt64 * 3)
@[export lean_fx_float] def mkFloat (n : Nat) : Option Float := some (n.toFloat / 4)
@[export lean_fx_bytes] def mkBytes (n : Nat) : ByteArray := ⟨(List.range n).toArray.map (·.toUInt8)⟩
@[export lean_fx_str] def mkStr (n : Nat) : String := String.ofList ((List.range n).map fun _ => 'é')
@[export lean_fx_arr] def mkArr (n : Nat) : Array (Except String Nat) :=
  (List.range n).toArray.map fun i => if i % 2 = 0 then .ok i else .error (toString i)
-- Every scalar type, with values that tell widths and signs apart.
@[export lean_fx_u16] def mkU16 (n : Nat) : Option UInt16 := some (n.toUInt16 * 13107)
@[export lean_fx_u32] def mkU32 (n : Nat) : Option UInt32 := some (n.toUInt32 * 858993459)
@[export lean_fx_i8] def mkI8 (n : Nat) : Option Int8 := some (-(n.toInt8 * 25))
@[export lean_fx_i16] def mkI16 (n : Nat) : Option Int16 := some (-(n.toInt16 * 6553))
@[export lean_fx_i32] def mkI32 (n : Nat) : Option Int32 := some (-(n.toInt32 * 429496729))
@[export lean_fx_i64] def mkI64 (n : Nat) : Option Int64 := some (-(n.toInt64 * 1844674407370955161))
@[export lean_fx_isize] def mkISize (n : Nat) : Option ISize := some (-(n.toISize * 3))
@[export lean_fx_usize] def mkUSize (n : Nat) : Option USize := some (n.toUSize * 0x3333333333333333)
@[export lean_fx_f32] def mkF32 (n : Nat) : Option Float32 := some (n.toFloat32 / 4)
@[export lean_fx_char] def mkChar (n : Nat) : Option Char := some (Char.ofNat (0x1d11a + n))
@[export lean_fx_bool] def mkBool (n : Nat) : Option Bool := some (n % 2 == 1)
@[export lean_fx_closure] def mkClosure (n : Nat) : Option (Nat → Nat) := some fun x => x + n
@[export lean_fx_thunk] def mkThunk (n : Nat) : Thunk Nat := Thunk.mk fun _ => n + 1

/-! User inductives for `deriving LeanRepr` (`tests/LeanFFICoreTests/DeriveTypes.lean`,
whose copy of this block `scripts/fixtures.sh` checks is identical). -/

-- BEGIN derived types
/-- Object, `UInt8`, `UInt64`, `Float`, `USize`, `Bool`, `Char` and `UInt16`
fields, and a proof. -/
structure Rec where
  name : String
  small : UInt8
  big : UInt64
  ratio : Float
  count : USize
  flag : Bool
  ch : Char
  half : UInt16
  n : Nat
  pos : 0 < n + 1

/-- An enumeration. -/
inductive Color where
  | red | green | blue

/-- Nullary and non-nullary constructors, with a type parameter. -/
inductive Shape (α : Type) where
  | empty
  | circle (r : UInt32) (label : α)
  | rect (w h : UInt16) (area : USize) (c : Color)
  | big (bits : UInt64) (scale : Float32)

/-- A trivial structure: one relevant field. -/
structure Meters where
  val : UInt64
  ok : val ≠ 0xffffffffffffffff

/-- A directly recursive type. -/
inductive Tree where
  | leaf (tag : UInt8)
  | node (l : Tree) (v : UInt32) (r : Tree)

/-- A wrapper whose field type transports `UInt64` along an erased proof
of an erased proposition. The compiler cannot reduce it while lowering,
so the wrapper is a `lean_object *` (the field boxed), not a `uint64_t`. -/
structure DepWrap where
  p : Prop
  h : True = p
  x : @Eq.rec Prop True (fun _ _ => Type) UInt64 p h

/-- `UInt64` behind a definition with an unused argument. -/
def NoDep (_ : Prop) : Type := UInt64

/-- A wrapper over it, which the compiler passes as a `uint64_t`. -/
structure NoDepW where
  p : Prop
  x : NoDep p
-- END derived types

@[export lean_fx_rec] def mkRec (n : Nat) : Rec :=
  { name := toString n, small := n.toUInt8 * 40, big := n.toUInt64 * 0x1111111111111111,
    ratio := n.toFloat / 4, count := n.toUSize * 1000, flag := n % 2 == 1,
    ch := Char.ofNat (0xe0 + n), half := n.toUInt16 * 0x1001, n := n + 1, pos := by omega }
@[export lean_fx_shapes] def mkShapes (n : Nat) : List (Shape Nat) :=
  [.empty, .circle (n.toUInt32 * 0x01010101) n,
   .rect n.toUInt16 (n.toUInt16 + 1) (n.toUSize * 7) (if n % 2 == 0 then .green else .blue),
   .big (n.toUInt64 <<< 60) (n.toFloat32 / 2)]
@[export lean_fx_colors] def mkColors (n : Nat) : List Color := [Color.red, .green, .blue].drop (n % 2)
@[export lean_fx_color] def mkColor (n : Nat) : Color := if n % 2 == 0 then .red else .blue
@[export lean_fx_meters] def mkMeters (n : Nat) : Option Meters :=
  let v := n.toUInt64 * 1000
  if h : v = 0xffffffffffffffff then none else some ⟨v, h⟩
@[export lean_fx_tree] def mkTree (n : Nat) : Tree :=
  .node (.leaf n.toUInt8) (n.toUInt32 * 1000) (.node (.leaf 1) 2 (.leaf 3))
@[export lean_fx_shape_lit] def shapeLit (_ : Unit) : List (Shape Nat) :=
  [.rect 1 2 3 .green, .circle 5 6, .big 7 0]
@[export lean_fx_nodep] def mkNoDep (n : Nat) : NoDepW := ⟨True, (n.toUInt64 * 7 : UInt64)⟩
@[export lean_fx_depwrap] def mkDepWrap (n : Nat) : DepWrap := ⟨True, rfl, (n.toUInt64 * 9 : UInt64)⟩
