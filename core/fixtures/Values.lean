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
