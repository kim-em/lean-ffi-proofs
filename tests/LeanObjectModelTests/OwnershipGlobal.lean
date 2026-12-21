/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalDomains

/-!
# `Uniq.sole` and `exclusive_frame` over the global invariant

Non-vacuity of `Uniq.sole_global` and `exclusive_frame_global`, on one
heap: the invocation owns a single-threaded `ByteArray` `P` at count 1,
and another `ByteArray` `W`; another thread holds a dying constructor
`X` (`some P`, an `Option ByteArray`) whose field it has moved out
without a count (the ledger's `stale` entry, as on
`lean_copy_expand_array`'s exclusive path between moving the elements
and freeing the old array). `P`'s count, 1, is its one held reference:
`RCSound` counts `X`'s edge as well, so it fails and the old lemmas do
not apply, while `GlobalInv` discounts the edge by its `stale` entry.
The new lemmas apply: `P`'s only edge is the `stale` one, and a write to
`P` keeps the fact at `W`.

The `stale` hypothesis of the frame is needed: `X`'s footprint holds
`P`, and the same write changes what `X` represents.
-/

namespace LeanObjectModelTests.OwnershipGlobal

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.GlobalDomains

/-- `X` (`0x200`, `some P`, held by its thread), `P` (`0x300`, the
invocation's, count 1: its edge from `X`, its held reference, and the
`stale` entry discounting the edge) and `W` (`0x400`). -/
def l : List (Nat × Obj) :=
  [(0x200, (⟨1, 8, 1, 1⟩, .ctor [0x300] [])), (0x300, bytes 1), (0x400, bytes 1)]

def hl : List (Nat × Nat) := [(0x200, 1), (0x300, 1), (0x400, 1)]

/-- `X`'s slot to `P`, whose reference has moved to the invocation. -/
def L : List InFlight := [.stale 0x200 0x300]

def V : AllocView := ⟨.ofList l, [], []⟩

theorem inv : GlobalInv V (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

/-- `RCSound` fails: `P`'s count is below its edge plus its held
reference, so `Uniq.sole` and `exclusive_frame` do not apply. -/
theorem not_rcSound : ¬ RCSound V.heap (heldOf hl) := by
  rintro ⟨S, hS, hb⟩
  have := hb 0x300 _ 1 rfl (by decide)
  rw [edgesFrom_support hS ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩] at this
  revert this; decide

theorem uniq : Uniq V.heap 0x300 := ⟨_, rfl, rfl⟩

theorem staleOnly : StaleOnly L 0x300 := fun x hx _ => by
  simp only [L, List.mem_singleton] at hx; subst hx; rfl

/-! ## `Uniq.sole` -/

/-- The invocation's reference is the only one held, and `P`'s only edge
is `X`'s `stale` slot: `NoRefsTo` fails, and `Uniq.sole_global` says
what replaces it. -/
example : heldOf hl 0x300 = 1 ∧
    (∀ c oc, V.heap c = some oc → oc.2.refs.count 0x300 = L.count (.stale c 0x300)) ∧
    ¬ NoRefsTo V.heap 0x300 :=
  ⟨(Uniq.sole_global inv uniq (show 1 ≤ heldOf hl 0x300 by decide) staleOnly).1,
    (Uniq.sole_global inv uniq (show 1 ≤ heldOf hl 0x300 by decide) staleOnly).2,
    fun h => h 0x200 _ rfl (by decide)⟩

/-! ## `exclusive_frame` -/

/-- A hypothetical in-place write of `P`, its three bytes rewritten (as
three `lean_byte_array_uset` calls on the exclusive array would, say):
any write that keeps the shape of every other object. -/
def H' : LeanHeap := V.heap.set 0x300 (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 3 [9, 9, 9])

theorem sameShape (a : Nat) (ha : a ≠ 0x300) : SameShape V.heap H' a := by
  unfold SameShape H'; rw [LeanHeap.set_apply]; simp [ha]

theorem ownedRefs_le (q : Nat) : ownedRefs [.owned] [.obj 0x300] q ≤ heldOf hl q := by
  by_cases hq : q = 0x300
  · subst hq; decide
  · have : ownedRefs [.owned] [.obj 0x300] q = 0 := by
      simp [ownedRefs, Ne.symm hq]
    omega

/-- `W`'s footprint is `W`, which has no `stale` entry to `P`. -/
theorem noStale_W : ∀ b, InFlight.stale b 0x300 ∈ L → ¬ Footprint V.heap 0x400 b := by
  intro b hb hf
  simp only [L, List.mem_singleton, InFlight.stale.injEq] at hb
  have := Footprint.eq_of_leaf (o := bytes 1) rfl (by decide) hf
  omega

/-- The fact at `W` survives the write to `P`. -/
example : LeanRepr.boxed H' (⟨#[1, 2, 3]⟩ : ByteArray) 0x400 :=
  exclusive_frame_global (ownL := [.owned]) (args := [.obj 0x300]) inv uniq
    (show 0 < ownedRefs [.owned] [.obj 0x300] 0x300 by decide) ownedRefs_le staleOnly (by decide) noStale_W sameShape (by decide)

/-- Without the `stale` hypothesis the frame fails: `X`'s fact reads `P`
through its `stale` slot (so the hypothesis fails at `X`), and the
write changes what `X` represents. -/
example : (∃ b, InFlight.stale b 0x300 ∈ L ∧ Footprint V.heap 0x200 b) ∧
    LeanRepr.boxed V.heap (some (⟨#[1, 2, 3]⟩ : ByteArray)) 0x200 ∧
    ¬ LeanRepr.boxed H' (some (⟨#[1, 2, 3]⟩ : ByteArray)) 0x200 :=
  ⟨⟨0x200, by simp [L], Footprint.root (by decide)⟩, by decide, by decide⟩

/-- The empty-ledger case asks only the old hypotheses: `W` alone, with
`P` unshared. -/
example : LeanRepr.boxed ((LeanHeap.ofList [(0x300, bytes 1), (0x400, bytes 1)]).set 0x300
      (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 3 [9, 9, 9])) (⟨#[1, 2, 3]⟩ : ByteArray) 0x400 :=
  exclusive_frame_global_nil (V := ⟨.ofList [(0x300, bytes 1), (0x400, bytes 1)], [], []⟩)
    (held := heldOf [(0x300, 1), (0x400, 1)]) (D := []) (p := 0x300) (ownL := [.owned]) (args := [.obj 0x300])
    ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩ ⟨_, rfl, rfl⟩
    (show 0 < ownedRefs [.owned] [.obj 0x300] 0x300 by decide)
    (fun q => by
      by_cases hq : q = 0x300
      · subst hq; decide
      · have : ownedRefs [.owned] [.obj 0x300] q = 0 := by simp [ownedRefs, Ne.symm hq]
        omega)
    (by decide) (fun a ha => by unfold SameShape; rw [LeanHeap.set_apply]; simp [ha])
    (by decide)

end LeanObjectModelTests.OwnershipGlobal
