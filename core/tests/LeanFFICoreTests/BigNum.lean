/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICore

/-!
# Big numbers (milestone 5)

The representations decide on small heaps, and the contracts compose: a
`Nat` extern written with `lean_nat_add` is correct on big values.
-/

namespace LeanFFICoreTests

open LeanFFI

/-- A big number object at 0x40 holding `2 ^ 64`. -/
def bigHeap : LeanHeap :=
  LeanHeap.ofList [(0x40, (mpzHdr, .mpz Layout.mpzObjSize 2 0x9000 (2 ^ 64 : Nat)))]

#guard decide (LeanRepr.boxed bigHeap (2 ^ 64 : Nat) 0x40)
#guard !decide (LeanRepr.boxed bigHeap (2 ^ 64 + 1 : Nat) 0x40)
#guard decide (LeanRepr.boxed bigHeap (2 ^ 64 : Int) 0x40)
-- a small value is never an mpz object, and a big one never boxed
#guard !decide (LeanRepr.boxed (.ofList [(0x40, (mpzHdr, .mpz Layout.mpzObjSize 1 0 (5 : Nat)))])
  (5 : Nat) 0x40)
#guard !decide (LeanRepr.boxed LeanHeap.empty (2 ^ 63 : Nat) (box (2 ^ 63)))
#guard decide (LeanRepr.boxed LeanHeap.empty (2 ^ 63 - 1 : Nat) (box (2 ^ 63 - 1)))
#guard decide (LeanRepr.boxed LeanHeap.empty (-1 : Int) (box (2 ^ 32 - 1)))
-- limbs and `_mp_size`
#guard limbCount (2 ^ 64 - 1) = 1 ∧ limbCount (2 ^ 64) = 2 ∧ limbCount 0 = 0
#guard mpzSize (-(2 ^ 70)) = -2
#guard limbsOf (2 ^ 64 + 3) = [3, 1]

/-- The bytes of the big number at 0x40, and its limbs at 0x9000. -/
def bigReader : ByteReader := fun x =>
  if 0x40 ≤ x ∧ x < 0x58 then
    (Obj.encode (mpzHdr, .mpz Layout.mpzObjSize 2 0x9000 (2 ^ 64 : Nat)))[x - 0x40]?
  else if 0x9000 ≤ x ∧ x < 0x9010 then (wordBytes [0, 1])[x - 0x9000]?
  else none

#guard decide (ObjAt bigReader 0x40 (mpzHdr, .mpz Layout.mpzObjSize 2 0x9000 (2 ^ 64 : Nat)))
#guard decide (MpzLimbsAt bigReader (mpzHdr, .mpz Layout.mpzObjSize 2 0x9000 (2 ^ 64 : Nat)))
#guard !decide (MpzLimbsAt bigReader (mpzHdr, .mpz Layout.mpzObjSize 2 0x9000 (2 ^ 64 + 1 : Nat)))
-- `_mp_size` is read: a value with another limb count is not `ObjAt` these bytes
#guard !decide (ObjAt bigReader 0x40 (mpzHdr, .mpz Layout.mpzObjSize 2 0x9000 (2 ^ 128 : Nat)))
#guard !decide (ObjAt bigReader 0x40 (mpzHdr, .mpz Layout.mpzObjSize 2 0x9000 (-(2 ^ 64) : Int)))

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

end LeanFFICoreTests
