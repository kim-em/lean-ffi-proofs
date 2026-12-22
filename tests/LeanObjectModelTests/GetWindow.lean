/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps

/-!
# A ref's get window (`PendingOp.refGet`)

The caller's frame holds the multi-threaded ref `g` (`0x100`), whose slot
holds the multi-threaded box `0x40`. Another thread's `lean_st_ref_get`
on `g` has exchanged the slot with null and not yet stored the word back
(`w`: `g`'s slot null, the window `refGet 0x100 0x40 false` in flight).
- In the heap the frame no longer reaches the box (`not_retained_w`), but
  reading the window's ref as holding its saved word (`GState.logHeap`) it
  does (`lretained_w`, `stable_w`): the path survives the window.
- No other thread's slot write of `g` is an `EnvStep.write` while the
  window is open (`write_blocked`: the runtime's other ref primitives spin).
- A second window on `g` is not well formed (`two_windows`), and a
  window opened on a protected ref is not an `EnvStep.pending`
  (`protected_excluded`: QREF).
-/

namespace LeanObjectModelTests.GetWindow

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps

def gHdr : ObjHdr := ⟨-2, 16, 0, Layout.tagRef⟩

/-- `g` holding the box. -/
def gb : Obj := (gHdr, .sealed .ref 16 [0x40])

/-- `g` with its slot taken by the window. -/
def g0 : Obj := (gHdr, .sealed .ref 16 [0])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x100, gb)]

def hf : Nat → Nat := heldOf [(0x100, 1)]

/-- Before the get. -/
def s : GState :=
  ⟨⟨.ofList l, [], [(0x40, 16), (0x100, 16)]⟩, fun _ => none, heldOf [(0x40, 1), (0x100, 2)], [],
    [], [], [], [], [], []⟩

/-- The window open: `g`'s slot null, the box's reference parked by the window. -/
def w : GState :=
  { s with
    V := { s.V with heap := s.V.heap.set 0x100 g0 }
    held := heldOf [(0x40, 2), (0x100, 2)]
    pend := [.refGet 0x100 0x40 false (.parked 0x100)] }

theorem w_g : w.V.heap 0x100 = some g0 := rfl

/-- The window's ref, as retention reads it, holds the saved word. -/
theorem w_log : w.logHeap 0x100 = some gb := rfl

theorem w_win : w.getWin 0x100 = some 0x40 := rfl

/-- A refill changes a null ref's slot alone. -/
example : ObjBody.refill 0x40 (.sealed .ref 16 [0x80]) = .sealed .ref 16 [0x80] := rfl
example : ObjBody.refill 0x40 (.sealed .thunk 24 [0, 0]) = .sealed .thunk 24 [0, 0] := rfl

/-- In the heap, the frame reaches `g` alone: its slot is null. -/
theorem retained_w {x : Nat} (h : Retained hf w x) : x = 0x100 := by
  induction h with
  | @root r hr =>
    by_cases e : r = 0x100
    · exact e
    · simp [hf, heldOf, List.lookup, beq_false_of_ne e] at hr
  | edge _ ho hlt _ ih =>
    subst ih; rw [w_g] at ho; cases ho
    simp [g0, ObjBody.refs] at hlt

theorem not_retained_w : ¬ Retained hf w 0x40 := fun h => by
  have := retained_w h; cases this

/-- **Reading the window's ref as holding its word, the frame retains the
box**: through `g`'s slot, as it will once the window closes. -/
theorem lretained_w : LRetained hf w 0x40 :=
  .edge (y := 0x100) (.root (by decide)) w_log (by decide) trivial

/-- The box is retained through a stable slot: `StableReach` reads the
window's ref with its word. -/
theorem stable_w : StableReach hf w 0x40 :=
  .edge (y := 0x100) (.root (by decide)) (LeanHeap.stable_eq_some w_log) (by decide) trivial

/-- **No slot write of `g` while the window is open**: `EnvStep.write`'s
last premise fails for it. -/
theorem write_blocked :
    ¬ ((∃ size v, g0.2 = .sealed .ref size v) → ∀ op ∈ w.pend, op.getWord? 0x100 = none) :=
  fun h => by
    have := h ⟨16, [0], rfl⟩ _ (List.mem_singleton_self _)
    simp [PendingOp.getWord?] at this

/-- Two windows on `g`. -/
def w2 : GState := { w with pend := [.refGet 0x100 0x40 false (.parked 0x100), .refGet 0x100 0x40 true (.parked 0x100)] }

theorem two_windows : ¬ (PendingOp.refGet 0x100 0x40 false (.parked 0x100)).OK w2 := fun h => by
  have h1 := h.2.2.2.1
  have : w2.winCount 0x100 = 2 := rfl
  omega

/-- **QREF**: with `g` protected, the window's opening, from `s` to `w`,
fails `EnvStep.pending`'s premise on the windows a step changes. -/
theorem protected_excluded :
    ¬ ∀ x v b l, w.pend.count (.refGet x v b l) ≠ s.pend.count (.refGet x v b l) → ¬ (x = 0x100) :=
  fun h => h 0x100 0x40 false (.parked 0x100) (by decide) rfl

/-- **A ref with an open window cannot be protected**: no discipline
protects `g` at `w` (`Discipline.winNotQ`), whatever the caller's frame
holds, so `Discipline.protect` asks that no window be open on the object it
protects. -/
theorem protect_forced {Q : Nat → Prop} {hf' : Nat → Nat} {mine : Nat → Nat} {res mk : Nat → Prop} :
    ¬ Discipline (fun a => Q a ∨ a = 0x100) hf' ⟨w, mine, res, mk⟩ :=
  fun hd => hd.winNotQ 0x100 0x40 false (.parked 0x100) (List.mem_singleton_self _) (.inr rfl)

end LeanObjectModelTests.GetWindow
