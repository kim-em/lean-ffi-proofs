/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnershipGlobal

/-!
# `BorrowKept`: a borrowed argument is kept alive by another reference

Non-vacuity of `BorrowKept`, `Uniq.not_borrowed`,
`exclusive_frame_borrowed` and `exclusive_frame_global_borrowed`, and
the case `BorrowKept` rules out:

- **Positive.** An in-place call `f (P : owned) (W : @& ByteArray)` on two
  `ByteArray`s at count 1, `P` (`0x300`) and `W` (`0x400`), the caller
  holding one reference to each. `BorrowKept` holds, `P` is not borrowed,
  and the fact at the borrowed `W` survives a write to `P`, sequentially
  and over the global invariant.
- **Rejected.** `f (P : owned) (P : @&)`, the caller's only reference to
  `P` passed both owned and borrowed. `BorrowedLive` and the count
  premise of `exclusive_frame` (`ownedRefs ≤ ext`) allow it, with
  `ext P = 1 = ownedRefs`, and `P` is exclusive with the right to mutate,
  so without `BorrowKept` the borrowed `P`'s fact would be left to a
  write of `P`. `BorrowKept` fails: Lean's compiler would have added an
  increment (count 2), and then `P` is not exclusive.
- **The write.** `ValueAt.byteArray_write` on a concrete view.
-/

namespace LeanObjectModelTests.BorrowKept

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.GlobalDomains

/-- `P` (`0x300`) and `W` (`0x400`), `ByteArray`s `#[1, 2, 3]` at count 1,
one reference to each held by the caller. -/
def l : List (Nat × Obj) := [(0x300, bytes 1), (0x400, bytes 1)]

def hl : List (Nat × Nat) := [(0x300, 1), (0x400, 1)]

def V : AllocView := ⟨.ofList l, [], []⟩

theorem inv : GlobalInv V (heldOf hl) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem rcSound : RCSound V.heap (heldOf hl) := inv.1.rcSound_nil

theorem uniq : Uniq V.heap 0x300 := ⟨_, rfl, rfl⟩

/-! ## Positive: `P` owned, `W` borrowed -/

abbrev own : List Own := [.owned, .borrowed]
abbrev args : List AbiVal := [.obj 0x300, .obj 0x400]

theorem borrowedArg_iff (a : Nat) : BorrowedArg own args a ↔ a = 0x400 := by
  simp [BorrowedArg]

/-- `W`'s count, 1, exceeds the references the call consumes, 0. -/
theorem borrowKept : BorrowKept V.heap own args := by
  intro a hb o n ha hn
  obtain rfl := (borrowedArg_iff a).mp hb
  have e : V.heap 0x400 = some (bytes 1) := rfl
  rw [e] at ha; cases ha
  have e : rcKind (bytes 1).1.rc = .st 1 := rfl
  rw [e] at hn; cases hn; decide

/-- The same from the caller's counted references (`BorrowKept.of_refs`). -/
example : BorrowKept V.heap own args :=
  BorrowKept.of_refs rcSound fun a hb => by
    obtain rfl := (borrowedArg_iff a).mp hb; decide

theorem rightToMutate : RightToMutate own args 0x300 := by unfold RightToMutate; decide

example : ¬ BorrowedArg own args 0x300 := uniq.not_borrowed borrowKept rightToMutate

theorem ownedRefs_le (q : Nat) : ownedRefs own args q ≤ heldOf hl q := by
  by_cases hq : q = 0x300
  · subst hq; decide
  · have : ownedRefs own args q = 0 := by simp [ownedRefs, Ne.symm hq]
    omega

/-- A write of `P`'s bytes, keeping every other object. -/
def H' : LeanHeap := V.heap.set 0x300 (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 3 [9, 9, 9])

theorem sameShape (a : Nat) (ha : a ≠ 0x300) : SameShape V.heap H' a := by
  unfold SameShape H'; rw [LeanHeap.set_apply]; simp [ha]

theorem fact_W : LeanRepr.boxed V.heap (⟨#[1, 2, 3]⟩ : ByteArray) 0x400 := by decide

/-- The fact at the borrowed `W` survives the write to `P`, with no
`w ≠ p` premise: `BorrowKept` gives it. -/
example : LeanRepr.boxed H' (⟨#[1, 2, 3]⟩ : ByteArray) 0x400 :=
  exclusive_frame_borrowed rcSound uniq rightToMutate ownedRefs_le borrowKept
    ((borrowedArg_iff _).mpr rfl) sameShape fact_W

/-- The same over the global invariant. -/
example : LeanRepr.boxed H' (⟨#[1, 2, 3]⟩ : ByteArray) 0x400 :=
  exclusive_frame_global_borrowed inv uniq rightToMutate ownedRefs_le (StaleOnly.nil _)
    borrowKept ((borrowedArg_iff _).mpr rfl) (fun _ hb => by cases hb) sameShape fact_W

/-! ## Rejected: the only reference passed both owned and borrowed -/

abbrev ownBoth : List Own := [.owned, .borrowed]
abbrev argsBoth : List AbiVal := [.obj 0x300, .obj 0x300]

/-- Everything else `exclusive_frame` asks holds: `BorrowedLive`,
`P` exclusive with the right to mutate, the consumed references within
the caller's (`ext P = 1 = ownedRefs`), and `P` passed borrowed. -/
example : BorrowedLive V.heap ownBoth argsBoth ∧ Uniq V.heap 0x300 ∧
    RightToMutate ownBoth argsBoth 0x300 ∧ (∀ q, ownedRefs ownBoth argsBoth q ≤ heldOf hl q) ∧
    heldOf hl 0x300 = 1 ∧ ownedRefs ownBoth argsBoth 0x300 = 1 ∧
    BorrowedArg ownBoth argsBoth 0x300 := by
  refine ⟨?_, uniq, by unfold RightToMutate; decide, fun q => ?_, by decide, by decide, by decide⟩
  · intro p hp _ a ha
    simp only [ownBoth, argsBoth, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases ha <;> exact .inr rfl
  · by_cases hq : q = 0x300
    · subst hq; decide
    · have : ownedRefs ownBoth argsBoth q = 0 := by simp [ownedRefs, Ne.symm hq]
      omega

/-- `BorrowKept` rejects the call: `P`'s count, 1, does not exceed the one
reference the call consumes. -/
example : ¬ BorrowKept V.heap ownBoth argsBoth := fun h =>
  absurd (h 0x300 (by decide) _ 1 rfl rfl) (by decide)

/-- With the increment Lean's `ExplicitRC` inserts for it (count 2),
`BorrowKept` holds, and `P` is no longer exclusive. -/
example : BorrowKept (V.heap.setRc 0x300 2) ownBoth argsBoth ∧ ¬ Uniq (V.heap.setRc 0x300 2) 0x300 := by
  refine ⟨fun a hb o n ha hn => ?_, by decide⟩
  have : a = 0x300 := by simpa [BorrowedArg] using hb
  subst this
  have e : V.heap.setRc 0x300 2 0x300 = some (⟨2, 0, 1, Layout.tagScalarArray⟩, .sarray 3 [1, 2, 3]) := by
    decide
  rw [e] at ha; cases ha
  have e : rcKind 2 = .st 2 := rfl
  rw [e] at hn; cases hn; decide

/-! ## The write, at the level of values -/

/-- A view holding the bytes `p ⇝ #[1, 2, 3]` reads at `0x300`: `m_size`
(3) and the data. -/
def view : ByteReader := fun a =>
  if 0x308 ≤ a ∧ a < 0x310 then (leBytes 8 3)[a - 0x308]?
  else if 0x318 ≤ a ∧ a < 0x31b then [1, 2, 3][a - 0x318]? else none

/-- The view after writing `[9, 8, 7]` over the data. -/
def view' : ByteReader := fun a =>
  if 0x318 ≤ a ∧ a < 0x31b then [9, 8, 7][a - 0x318]? else view a

theorem before : (0x300 : Nat) ⇝[.aarch64_va48; view] (⟨#[1, 2, 3]⟩ : ByteArray) :=
  ValueAt.byteArray_ofView (by decide) (by decide) (by decide)

/-- The write keeps the size and holds the new bytes. -/
example : (0x300 : Nat) ⇝[.aarch64_va48; view'] (⟨[9, 8, 7].toArray⟩ : ByteArray) :=
  before.byteArray_write
    (fun x hx => by
      have : ¬ (0x318 ≤ x ∧ x < 0x31b) := by
        have : (⟨#[1, 2, 3]⟩ : ByteArray).size = 3 := rfl
        simp only [Layout.sarrayDataOff] at hx; omega
      simp [view', this])
    (by decide) rfl

/-- The write lemma's span premise is needed: a view that also changes
`m_size` no longer holds a three-byte array. -/
example : ¬ (0x300 : Nat) ⇝[.aarch64_va48; fun a => if a = 0x308 then some 4 else view' a]
    (⟨[9, 8, 7].toArray⟩ : ByteArray) := fun h =>
  absurd (h.byteArray_size 0 (by decide)) (by decide)

end LeanObjectModelTests.BorrowKept
