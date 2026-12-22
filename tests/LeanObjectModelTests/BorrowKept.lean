/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnershipGlobal

/-!
# `BorrowKept`: at entry, a borrowed argument is counted by a reference the call does not consume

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
- **The write.** `ValueAt.byteArray_write` on a concrete view, and with
  `ValueAt.frame_borrowed` on the encoded memory: `P` holds the new
  bytes and the borrowed `W` keeps its value.
- **A derived borrow.** The extra reference is a heap edge:
  `BorrowKept` holds (`BorrowKept.of_edges`) where counted references
  outside the heap alone (`BorrowKept.of_refs`'s premise) fail.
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

/-- The same parameters as `f`, with `P` in both positions. -/
abbrev argsBoth : List AbiVal := [.obj 0x300, .obj 0x300]

/-- Everything else `exclusive_frame` asks holds: `BorrowedLive`,
`P` exclusive with the right to mutate, the consumed references within
the caller's (`ext P = 1 = ownedRefs`), and `P` passed borrowed. -/
example : BorrowedLive V.heap own argsBoth ∧ Uniq V.heap 0x300 ∧
    RightToMutate own argsBoth 0x300 ∧ (∀ q, ownedRefs own argsBoth q ≤ heldOf hl q) ∧
    heldOf hl 0x300 = 1 ∧ ownedRefs own argsBoth 0x300 = 1 ∧
    BorrowedArg own argsBoth 0x300 := by
  refine ⟨?_, uniq, by unfold RightToMutate; decide, fun q => ?_, by decide, by decide, by decide⟩
  · intro p hp _ a ha
    simp only [own, argsBoth, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases ha <;> exact .inr rfl
  · by_cases hq : q = 0x300
    · subst hq; decide
    · have : ownedRefs own argsBoth q = 0 := by simp [ownedRefs, Ne.symm hq]
      omega

/-- `BorrowKept` rejects the call: `P`'s count, 1, does not exceed the one
reference the call consumes. -/
example : ¬ BorrowKept V.heap own argsBoth := fun h =>
  absurd (h 0x300 (by decide) _ 1 rfl rfl) (by decide)

/-- With the increment Lean's `ExplicitRC` inserts for it (count 2),
`BorrowKept` holds, and `P` is no longer exclusive. -/
example : BorrowKept (V.heap.setRc 0x300 2) own argsBoth ∧ ¬ Uniq (V.heap.setRc 0x300 2) 0x300 := by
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
`m_size` writes outside the data span, and no longer holds a three-byte
array. -/
example : ¬ WritesOnly view (fun a => if a = 0x308 then some 4 else view' a) (0x300 + 24) 3 ∧
    ¬ (0x300 : Nat) ⇝[.aarch64_va48; fun a => if a = 0x308 then some 4 else view' a]
      (⟨[9, 8, 7].toArray⟩ : ByteArray) :=
  ⟨fun h => absurd (h 0x308 (.inl (by decide))) (by decide),
    fun h => absurd (h.byteArray_size 0 (by decide)) (by decide)⟩

/-! ## The write and the borrowed argument, from the encoded memory -/

/-- Some memory encodes `P` and `W`. -/
theorem encodes : ∃ rd, Encodes .aarch64_va48 V.heap rd :=
  let ⟨rd, h, _⟩ := HeapListOK.encodes_within (A := .aarch64_va48) (l := l) (by decide) (by decide)
  ⟨rd, h⟩

theorem fact_P : IsByteArray V.heap 0x300 (⟨#[1, 2, 3]⟩ : ByteArray) :=
  (by decide : LeanRepr.boxed V.heap (⟨#[1, 2, 3]⟩ : ByteArray) 0x300)

/-- The call writes `[9, 8, 7]` over `P`'s data in the encoded memory:
`P` holds the new bytes and the borrowed `W` keeps its value, in the
view after the write, with no `w ≠ p` premise. -/
example : ∃ rd, Encodes .aarch64_va48 V.heap rd ∧
    let rd' : ByteReader := fun a => if 0x318 ≤ a ∧ a < 0x31b then [9, 8, 7][a - 0x318]? else rd a
    ((0x300 : Nat) ⇝[.aarch64_va48; rd'] (⟨[9, 8, 7].toArray⟩ : ByteArray)) ∧
      ((0x400 : Nat) ⇝[.aarch64_va48; rd'] (⟨#[1, 2, 3]⟩ : ByteArray)) := by
  obtain ⟨rd, hE⟩ := encodes
  refine ⟨rd, hE, ?_⟩
  intro rd'
  have hW : WritesOnly rd rd' (0x300 + Layout.sarrayDataOff) (⟨#[1, 2, 3]⟩ : ByteArray).size :=
    fun x hx => by
      have : ¬ (0x318 ≤ x ∧ x < 0x31b) := by
        have : (⟨#[1, 2, 3]⟩ : ByteArray).size = 3 := rfl
        simp only [Layout.sarrayDataOff] at hx; omega
      simp [rd', this]
  have hP : (0x300 : Nat) ⇝[.aarch64_va48; rd] (⟨#[1, 2, 3]⟩ : ByteArray) := ⟨V.heap, hE.toView, fact_P⟩
  refine ⟨hP.byteArray_write hW (fun i hi => ?_) rfl, ?_⟩
  · have hi3 : i < 3 := hi
    have e : ¬ (0x318 + i < 0x318) := by omega
    simp only [rd', Layout.sarrayDataOff, show 0x318 ≤ 0x300 + 24 + i by omega,
      show 0x300 + 24 + i < 0x31b by omega, and_self, ite_true]
    simp only [show 0x300 + 24 + i - 0x318 = i by omega]
    rcases i with _ | _ | _ | i <;> first | rfl | omega
  · exact ValueAt.frame_borrowed hE rcSound uniq rightToMutate ownedRefs_le borrowKept
      ((borrowedArg_iff _).mpr rfl) (IsByteArray.data_in_extent hE fact_P) hW fact_W

/-! ## A derived borrow: the extra reference is a heap edge

`X` (`0x200`, `some W`, the caller's) holds `W` (`0x400`) in a field.
The caller projects `W` from `X`, which stays live, and passes it owned
and borrowed: `ExplicitRC` adds one increment for the owned position and
none for the borrowed one, a derived borrow (the parent's field keeps it).
`W`'s count is 2: `X`'s edge and the increment. The caller's counted
references to `W` outside the heap are the increment alone, so
`ownedRefs W + 1 ≤ ext W` fails while `BorrowKept` holds: the extra
reference is the heap edge, which `BorrowKept.of_edges` counts. -/

def ld : List (Nat × Obj) := [(0x200, (⟨1, 16, 1, 1⟩, .ctor [0x400] [])), (0x400, bytes 2)]

def hld : List (Nat × Nat) := [(0x200, 1), (0x400, 1)]

def Vd : AllocView := ⟨.ofList ld, [], []⟩

theorem rcSound_d : RCSound Vd.heap (heldOf hld) :=
  (globalCount_of_check (l := ld) (hl := hld) (L := []) (D := []) (by decide)).rcSound_nil

abbrev argsD : List AbiVal := [.obj 0x400, .obj 0x400]

theorem support_d : Support Vd.heap (ld.map (·.1)) := ⟨by decide, fun _ ha => lookup_isSome_mem ha⟩

example : BorrowKept Vd.heap own argsD ∧
    ¬ (∀ a, BorrowedArg own argsD a → ownedRefs own argsD a + 1 ≤ heldOf hld a) := by
  refine ⟨BorrowKept.of_edges rcSound_d support_d fun a hb => ?_, fun h => ?_⟩
  · have : a = 0x400 := by simpa [BorrowedArg] using hb
    subst this; decide
  · exact absurd (h 0x400 (by decide)) (by decide)

end LeanObjectModelTests.BorrowKept
