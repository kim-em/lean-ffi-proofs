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

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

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

#guard decide (ObjAt A bigReader 0x40 (bigObj 1 17 (bigNatBytes (2 ^ 64))))
-- `m_size` and the bytes are read
#guard !decide (ObjAt A bigReader 0x40 (bigObj 1 17 (bigNatBytes (2 ^ 64 + 1))))
#guard !decide (ObjAt A bigReader 0x40 (bigObj 1 17 (bigIntBytes (-(2 ^ 64)))))

/-- `add2(n) = lean_nat_add(n, lean_box(2))` is correct for every `Nat`,
small or big: its result represents `n + 2`, the view stays consistent,
the call produces only its result, and no object of the caller changes. -/
theorem add2_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a n r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (ha : LeanRepr.boxed V.heap n a)
    (h : NatAdd E a (box 2) V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ LeanRepr.boxed V'.heap (n + 2) r ∧ ∀ c o, V.heap c = some o → V'.heap c = some o := by
  obtain ⟨h1, h2, -, h4⟩ := natAdd_correct hV hS ha ((IsNat.small (by decide)).mpr rfl) h
  exact ⟨h1, h2, h4⟩

/-- `lt(m, n) = lean_nat_dec_lt(m, n)` decides `m < n` on big values. -/
theorem lt_correct {V V' : AllocView} {rd rd' : ByteReader} {a1 a2 m n : Nat} {b : Bool}
    (h1 : LeanRepr.boxed V.heap m a1) (h2 : LeanRepr.boxed V.heap n a2)
    (h : NatDecLt a1 a2 V rd (.ok (b, V', rd'))) : b = decide (m < n) ∧ V' = V ∧ rd' = rd :=
  natDecLt_correct h1 h2 h

/-! ## The owned conversions' domains (`LeanObjectModel.BigNumMore`) -/

/-- An owned one-object view: `o` at 0x40, an allocator-backed block of
its extent, with the count `o` has. -/
def ownedView (o : Obj) : AllocView := ⟨LeanHeap.ofList [(0x40, o)], [], [(0x40, o.extent)]⟩

/-- The view's counts are sound for one reference held by the caller,
when `o` refers to nothing and its count is 1 or 2. -/
theorem ownedView_sound (o : Obj) (hr : o.2.refs = []) (hc : o.1.rc = 1 ∨ o.1.rc = 2) :
    RCSoundMT (ownedView o).heap (single 0x40) := by
  refine ⟨[0x40], ⟨by simp, fun a ha => ?_⟩, fun a o' n ha hn => ?_⟩
  · simp only [ownedView, LeanHeap.ofList, List.lookup] at ha
    split at ha
    · rename_i h; simp at h; simp [h]
    · simp at ha
  · simp only [ownedView, LeanHeap.ofList, List.lookup] at ha
    split at ha
    · rename_i h
      simp only [beq_iff_eq] at h; subst h; cases ha
      have he : edgesFrom (LeanHeap.ofList [(0x40, o)]) [0x40] 0x40 = 0 := by
        simp [edgesFrom, LeanHeap.ofList, hr]
      simp only [ownedView, he, single_self, Nat.zero_add]
      rcases hc with h | h <;> rw [h] at hn <;> simp [rcKind, RcKind.logical] at hn <;> omega
    · simp at ha

/-- `DropPre` holds of the caller's one owned reference to 0x40 in an
owned view. -/
theorem ownedView_dropPre (o : Obj) (hr : o.2.refs = []) (hc : o.1.rc = 1 ∨ o.1.rc = 2)
    (ht : ∀ size fs, o.2 ≠ .sealed .task size fs) :
    DropPre (single 0x40) (single 0x40) 0x40 (ownedView o) := by
  have h40 : (ownedView o).heap 0x40 = some o := by simp [ownedView, LeanHeap.ofList]
  refine ⟨⟨ownedView_sound o hr hc, fun _ => Nat.le_refl _, by simp [single]⟩,
    by simp [LeanHeap.Live, h40], fun c hc' o' ho' => ?_⟩
  have := Reachable.eq_of_leaf h40 hr hc'.reachable
  subst this
  rw [h40] at ho'; cases ho'
  refine ⟨?_, by unfold Packable; decide, ht⟩
  unfold AllocBacked
  split <;> simp [ownedView]

/-- The big `Int` `2 ^ 64`, a `ByteArray` of its sixteen bytes at count 1. -/
def int64Obj : Obj := bigObj 1 16 (bigIntBytes (2 ^ 64))

/-- `lean_big_int_to_nat`'s domain is not empty: `2 ^ 64`, owned. -/
theorem bigIntToNatPre_dom : BigIntToNatPre (single 0x40) (single 0x40) 0x40 (ownedView int64Obj) :=
  ⟨⟨2 ^ 64, by decide, by decide, fun h => absurd h (by decide)⟩, by decide,
    (ownedView_dropPre _ (by simp [int64Obj, bigObj, ObjBody.refs, ObjBody.fields])
      (.inl rfl) (by simp [int64Obj, bigObj])).1⟩

/-- A big `Int` whose value, `2 ^ 40`, is a small `Nat`. -/
def int40Obj : Obj := bigObj 1 8 (bigIntBytes (2 ^ 40))

/-- The domain's dropping path is not empty either: `2 ^ 40`, owned. -/
theorem bigIntToNatPre_dom_small :
    BigIntToNatPre (single 0x40) (single 0x40) 0x40 (ownedView int40Obj) :=
  have hd := ownedView_dropPre _ (by simp [int40Obj, bigObj, ObjBody.refs, ObjBody.fields])
    (.inl rfl) (by simp [int40Obj, bigObj])
  ⟨⟨2 ^ 40, by decide, by decide, fun _ => hd⟩, by decide, hd.1⟩

/-- Its contract has a return there: `2 ^ 64` itself, a big `Nat`. -/
theorem bigIntToNat_satisfiable (rd : ByteReader) :
    BigIntToNat 0x40 (ownedView int64Obj) rd (.ok (0x40, ownedView int64Obj, rd)) ∧
      IsNat (ownedView int64Obj).heap 0x40 (2 ^ 64) :=
  ⟨⟨2 ^ 64, by decide, by simp only [show ¬ SmallNat (2 ^ 64 : Int).toNat by decide, ite_false]⟩,
    by decide⟩

/-- The string `"1_2"`, at count `rc`. -/
def litObj (rc : Int) : Obj := (⟨rc, 0, 0, Layout.tagString⟩, .string 4 3 "1_2".toUTF8.data.toList)

/-- `lean_decode_decimal_lit`'s domain is not empty: `"1_2"`, owned. -/
theorem decodeDecimalLitPre_dom :
    DecodeDecimalLitPre (single 0x40) (single 0x40) 0x40 (ownedView (litObj 2)) :=
  ⟨⟨"1_2", ⟨by decide, ⟨2, 0, 0, Layout.tagString⟩, 4, by
    simp only [ownedView, LeanHeap.ofList, List.lookup, litObj]; decide, rfl⟩, by decide, by decide⟩,
    ownedView_dropPre _ (by simp [litObj, ObjBody.refs, ObjBody.fields]) (.inr rfl)
      (by simp [litObj])⟩

-- the literal's value, its underscores dropped; other bytes give `none`
#guard decimalLitValue "1_2".toUTF8.data.toList = some 12
#guard decimalLitValue "__".toUTF8.data.toList = some 0
#guard decimalLitValue "".toUTF8.data.toList = some 0
#guard decimalLitValue "0x1".toUTF8.data.toList = none
#guard decimalLitValue "1 2".toUTF8.data.toList = none

/-- A literal's call that drops a shared string: its count 2 becomes 1,
and the result is `some 12`, whose box the contract's `NatResult` gives
before a fresh constructor. Here: the contract's drop has a return. -/
theorem decodeDecimalLit_drop (rd : ByteReader) :
    ∃ V₁ rd₁, DecRef 0x40 (ownedView (litObj 2)) rd (.ok (V₁, rd₁)) := by
  obtain ⟨rd₁, hw, hb⟩ := writeRc_exists rd 0x40 1
  exact ⟨_, rd₁, litObj 2, rfl, by
    simp only [litObj, show decRef 2 = some 1 by decide, show ((1 : Int) = 2) = False by decide,
      ite_false]
    exact ⟨litObj 2, rfl, rfl, hw, hb⟩⟩

/-- `lean_nat_mul` on two big values is correct. -/
example {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatMul E a1 a2 V rd (.ok (r, V', rd'))) :
    IsNat V'.heap r (n1 * n2) :=
  (natMul_correct hV hS h1 h2 h).2.1

-- the transcribed hash: one digit is itself, two are mixed
#guard bigHash (2 ^ 63) = 2 ^ 63
#guard bigHash (2 ^ 64 + 5) = mixHash64 5 1
#guard bigDigits (2 ^ 128 + 2 ^ 64 * 3 + 7) = [7, 3, 1]

end LeanObjectModelTests
