/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Big numbers (milestone 5)

The representations decide on small heaps, and the contracts compose: a
`Nat` extern written with `lean_nat_add` is correct on big values.
-/

namespace LeanObjectModelTests

open LeanObjectModel

/-- A heap holding one big number object at 0x40: a `ByteArray` with
the bytes `bs`, at capacity `bs.length + 1` as `Big.zeros` leaves it. -/
def bigHeap (bs : List UInt8) : LeanHeap := LeanHeap.ofList [(0x40, bigObj 1 (bs.length + 1) bs)]

-- `2 ^ 64` is two digits, least significant first
#guard bigNatBytes (2 ^ 64) = List.replicate 8 0 ++ [1] ++ List.replicate 7 0
#guard digitCount (2 ^ 64 - 1) = 1 ∧ digitCount (2 ^ 64) = 2 ∧ digitCount 0 = 0
#guard (bigNatBytes (2 ^ 64 + 3)).length = 16 ∧ (bigNatBytes (2 ^ 64 + 3))[0]! = 3
-- a negative `Int` ends in the sign byte `1`
#guard bigIntBytes (-(2 ^ 64)) = bigNatBytes (2 ^ 64) ++ [1]
#guard bigIntBytes (2 ^ 40) = leBytes 8 (2 ^ 40)

#guard decide (LeanRepr.boxed (bigHeap (bigNatBytes (2 ^ 64))) (2 ^ 64 : Nat) 0x40)
#guard !decide (LeanRepr.boxed (bigHeap (bigNatBytes (2 ^ 64))) (2 ^ 64 + 1 : Nat) 0x40)
#guard decide (LeanRepr.boxed (bigHeap (bigNatBytes (2 ^ 64))) (2 ^ 64 : Int) 0x40)
#guard !decide (LeanRepr.boxed (bigHeap (bigNatBytes (2 ^ 64))) (-(2 ^ 64) : Int) 0x40)
#guard decide (LeanRepr.boxed (bigHeap (bigIntBytes (-(2 ^ 64)))) (-(2 ^ 64) : Int) 0x40)
#guard !decide (LeanRepr.boxed (bigHeap (bigIntBytes (-(2 ^ 64)))) (2 ^ 64 : Nat) 0x40)
-- a leading zero digit is not a `BigNat`
#guard !decide (LeanRepr.boxed (bigHeap (bigNatBytes (2 ^ 64) ++ List.replicate 8 0))
  (2 ^ 64 : Nat) 0x40)
-- a small value is never an object, and a big one never boxed
#guard !decide (LeanRepr.boxed (bigHeap (bigNatBytes 5)) (5 : Nat) 0x40)
#guard !decide (LeanRepr.boxed LeanHeap.empty (2 ^ 63 : Nat) (box (2 ^ 63)))
#guard decide (LeanRepr.boxed LeanHeap.empty (2 ^ 63 - 1 : Nat) (box (2 ^ 63 - 1)))
#guard decide (LeanRepr.boxed LeanHeap.empty (-1 : Int) (box (2 ^ 32 - 1)))
-- `2 ^ 40` is a small `Nat` but a big `Int`
#guard decide (LeanRepr.boxed (bigHeap (bigIntBytes (2 ^ 40))) (2 ^ 40 : Int) 0x40)
#guard !decide (LeanRepr.boxed (bigHeap (bigIntBytes (2 ^ 40))) (2 ^ 40 : Nat) 0x40)
-- the element size is read: an eight-byte-element array is not a big number
#guard !decide (LeanRepr.boxed (LeanHeap.ofList [(0x40, bigObj 8 3 (bigNatBytes (2 ^ 64)))])
  (2 ^ 64 : Nat) 0x40)

/-- The bytes of the big number `2 ^ 64` at 0x40. -/
def bigReader : ByteReader := fun x =>
  if 0x40 ≤ x ∧ x < 0x40 + 41 then
    (Obj.encode (bigObj 1 17 (bigNatBytes (2 ^ 64))))[x - 0x40]?
  else none

#guard decide (ObjAt bigReader 0x40 (bigObj 1 17 (bigNatBytes (2 ^ 64))))
-- `m_size` and the bytes are read
#guard !decide (ObjAt bigReader 0x40 (bigObj 1 17 (bigNatBytes (2 ^ 64 + 1))))
#guard !decide (ObjAt bigReader 0x40 (bigObj 1 17 (bigIntBytes (-(2 ^ 64)))))

/-- `add2(n) = lean_nat_add(n, lean_box(2))` is correct for every `Nat`,
small or big: its result represents `n + 2`, the view stays consistent,
the call produces only its result, and no object of the caller changes. -/
theorem add2_correct {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a n r : Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (ha : LeanRepr.boxed V.heap n a)
    (h : NatAdd E a (box 2) V rd (.ok (r, V', rd'))) :
    V'.WF rd' ∧ LeanRepr.boxed V'.heap (n + 2) r ∧ ∀ c o, V.heap c = some o → V'.heap c = some o := by
  obtain ⟨h1, h2, -, h4⟩ := natAdd_correct hV hS ha ((IsNat.small (by decide)).mpr rfl) h
  exact ⟨h1, h2, h4⟩

/-- `lt(m, n) = lean_nat_dec_lt(m, n)` decides `m < n` on big values. -/
theorem lt_correct {V V' : AllocView} {rd rd' : ByteReader} {a1 a2 m n : Nat} {b : Bool}
    (h1 : LeanRepr.boxed V.heap m a1) (h2 : LeanRepr.boxed V.heap n a2)
    (h : NatDecLt a1 a2 V rd (.ok (b, V', rd'))) : b = decide (m < n) ∧ V' = V ∧ rd' = rd :=
  natDecLt_correct h1 h2 h

end LeanObjectModelTests
