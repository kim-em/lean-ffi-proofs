/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.DropGlobal

/-!
# The cold drop returns in its domain, on small heaps

`Deletion.exists_of_globalCount` and `DropPreGlobal.exists_decRefCold`
(`LeanObjectModel/DropTotal.lean`).

- **The loop's order** (`H₁`): `a` refers to `b` then `d`, both refer to
  `c` at count 2, all three parents at count 1. The deletion exists
  (`del₁`), and its free order is the loop's LIFO order `[a, d, b, c]`
  (`order₁`): `d`'s drop of `c` only decrements it, `b`'s exhausts it.
- **Two equal slots, a survivor and a surviving cycle** (`H₂`): `a`
  refers twice to `b` at count 2 (exhausted on the second slot) and once
  to a multi-threaded `s` at `-3` that two threads also hold; an
  unreachable cycle `p ↔ q` is not freed. The order is `[a, b]`, and the
  survivor's count after the deletion is `-2` (`surv₂`).
- **The outcome** at the pending-copy fixture of `DropGlobal` (its root at
  `1`, its pending increment on a survivor): an `.ok` outcome
  (`outcome_copy`); and the three arms of `decRefCold`: free at `-1`,
  move at `-2`, leave at `2` (`cold_arms`), the last why the theorem has
  no premise on the root's count.
- **Each premise of `Deletion.exists_of_globalCount` is needed**:
  - the ledger premise's target restriction (`N₁`): `a → [c, c]`, both at
    `-1`, with a pending increment on `c`. The global count holds; the
    loop queues `c` twice (`[a, c, c]`), so no deletion exists;
  - its source restriction (`N₂`): the same heap with a `stale a c` entry
    instead;
  - the held reference (`N₃`): a root at count 1 whose only reference is
    its own slot, held by no thread. The global count and the ledger
    premise hold; the loop never ends;
  - the final drop (`N₄`): a root at count 2 is not freed by one drop.
  Each states the other premises holding. The root's liveness is no
  premise: the held reference gives it (`GlobalCount.held_live`).
-/

namespace LeanObjectModelTests.DropTotal

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- Two `delLoop` results from the same state agree. -/
theorem delLoop_det {H : LeanHeap} {n m : Nat} {cnt : Nat → Int} {o : Nat} {todo R₁ R₂ : List Nat}
    (h₁ : delLoop H n cnt o todo = some R₁) (h₂ : delLoop H m cnt o todo = some R₂) : R₁ = R₂ := by
  have e₁ := delLoop_mono m h₁
  have e₂ := delLoop_mono n h₂
  rw [Nat.add_comm] at e₂
  rw [e₁] at e₂; cases e₂; rfl

/-- The counts the loop starts from. -/
def cnt₀ (H : LeanHeap) : Nat → Int := fun c => ((H c).map (·.1.rc)).getD 0

/-- A constructor at count `rc` with the fields `fs`. -/
def node (rc : Int) (fs : List Nat) : Obj := (⟨rc, 8 + 8 * fs.length, fs.length, 0⟩, .ctor fs [])

/-! ## The loop's order -/

def l₁ : List (Nat × Obj) :=
  [(0x100, node 1 [0x200, 0x300]), (0x200, node 1 [0x400]), (0x300, node 1 [0x400]),
    (0x400, node 2 [])]

def H₁ : LeanHeap := .ofList l₁

theorem inv₁ : GlobalCount H₁ (heldOf [(0x100, 1)]) [] [] := globalCount_of_check (by decide)

theorem del₁ : ∃ F H', Deletion H₁ 0x100 F H' :=
  Deletion.exists_of_globalCount inv₁ (DropLedgerOK.nil _ _) (by decide) fun o ho => by cases ho; decide

theorem loop₁ : delLoop H₁ 4 (cnt₀ H₁) 0x100 [] = some [0x100, 0x300, 0x200, 0x400] := by decide

/-- **The free order is the loop's LIFO order**. -/
theorem order₁ {F : List Nat} {H' : LeanHeap} (h : Deletion H₁ 0x100 F H') :
    F = [0x100, 0x300, 0x200, 0x400] := by
  obtain ⟨fuel, hf⟩ := h.lifo
  exact delLoop_det hf loop₁

/-! ## Two equal slots, a survivor and a surviving cycle -/

def l₂ : List (Nat × Obj) :=
  [(0x100, node 1 [0x200, 0x200, 0x300]), (0x200, node 2 []), (0x300, node (-3) []),
    (0x500, node 1 [0x600]), (0x600, node 1 [0x500])]

def H₂ : LeanHeap := .ofList l₂

theorem inv₂ : GlobalCount H₂ (heldOf [(0x100, 1), (0x300, 2)]) [] [] := globalCount_of_check (by decide)

theorem del₂ : ∃ F H', Deletion H₂ 0x100 F H' :=
  Deletion.exists_of_globalCount inv₂ (DropLedgerOK.nil _ _) (by decide) fun o ho => by cases ho; decide

theorem loop₂ : delLoop H₂ 2 (cnt₀ H₂) 0x100 [] = some [0x100, 0x200] := by decide

/-- **The survivor's count**, and the cycle untouched. -/
theorem surv₂ {F : List Nat} {H' : LeanHeap} (h : Deletion H₂ 0x100 F H') :
    F = [0x100, 0x200] ∧ H' 0x300 = some (node (-2) []) ∧ H' 0x500 = some (node 1 [0x600]) := by
  obtain ⟨fuel, hf⟩ := h.lifo
  have hF := delLoop_det hf loop₂
  subst hF
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨rc', h1, h2⟩ := h.survivors 0x300 (node (-3) []) rfl (by decide)
    rw [show decN (node (-3) []).1.rc (edgesFrom H₂ [0x100, 0x200] 0x300) = some (-2) by decide] at h1
    cases h1; rw [h2]; rfl
  · obtain ⟨rc', h1, h2⟩ := h.survivors 0x500 (node 1 [0x600]) rfl (by decide)
    rw [show decN (node 1 [0x600]).1.rc (edgesFrom H₂ [0x100, 0x200] 0x500) = some 1 by decide] at h1
    cases h1; rw [h2]; rfl

/-! ## The outcome -/

/-- **The pending-copy fixture's drop returns**: its root `P` at `1`, the
copied element's pending increment on a survivor. -/
theorem outcome_copy {rd : ByteReader} (hV : DropGlobal.V.WF .aarch64_va48 rd) :
    ∃ V' rd', DecRefCold 0x400 DropGlobal.V rd (.ok (V', rd')) :=
  (DropGlobal.pre hV).exists_decRefCold

/-- `decRefCold`'s arms: it frees at `-1`, moves `-2` to `-1`, and leaves
a single-threaded `2` (`lean_dec_ref_cold` is not called there, but its
outcome exists). -/
theorem cold_arms : decRefCold (-1) = none ∧ decRefCold (-2) = some (-1) ∧ decRefCold 2 = some 2 := by
  decide

/-! ## Each premise is needed -/

/-- The objects of `a → [c, c]`, both at `-1`. -/
def lN : List (Nat × Obj) := [(0x100, node (-1) [0x200, 0x200]), (0x200, node (-1) [])]

def HN : LeanHeap := .ofList lN

/-- The loop queues `c` twice. -/
theorem loopN : delLoop HN 3 (cnt₀ HN) 0x100 [] = some [0x100, 0x200, 0x200] := by decide

theorem no_deletionN {F : List Nat} {H' : LeanHeap} : ¬ Deletion HN 0x100 F H' := fun h => by
  obtain ⟨fuel, hf⟩ := h.lifo
  have hF := delLoop_det hf loopN
  have := h.nodup
  rw [hF] at this
  revert this; decide

/-- `c` can be exhausted by the drop of `a` (`a`'s two slots). -/
theorem exhN : DropExhausts HN 0x100 0x200 :=
  .mk (n := 1) [0x100] rfl (by decide) (by decide)
    (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact .mk (n := 1) [] rfl (by decide) List.nodup_nil (by simp) (by decide))
    (by decide)

/-- **The ledger's target restriction** (`N₁`): a pending increment on
`c`. The global count holds, the root is held and at its final drop, the
ledger premise fails, and no deletion exists. -/
theorem N₁ : GlobalCount HN (heldOf [(0x100, 1)]) [.incPending 0x200] [] ∧
    1 ≤ heldOf [(0x100, 1)] 0x100 ∧ (∀ o, HN 0x100 = some o → decRef o.1.rc = none) ∧
    ¬ DropLedgerOK [.incPending 0x200] HN 0x100 ∧ ¬ ∃ F H', Deletion HN 0x100 F H' :=
  ⟨globalCount_of_check (by decide), by decide, fun o ho => by cases ho; decide,
    fun h => by have := (h _ (List.mem_singleton_self _) 0x200 exhN).1 rfl; simp [InFlight.src] at this,
    fun ⟨_, _, h⟩ => no_deletionN h⟩

/-- **The ledger's source restriction** (`N₂`): a `stale` entry from `a`
to `c` instead. -/
theorem N₂ : GlobalCount HN (heldOf [(0x100, 1)]) [.stale 0x100 0x200] [] ∧
    1 ≤ heldOf [(0x100, 1)] 0x100 ∧ (∀ o, HN 0x100 = some o → decRef o.1.rc = none) ∧
    ¬ DropLedgerOK [.stale 0x100 0x200] HN 0x100 ∧ ¬ ∃ F H', Deletion HN 0x100 F H' :=
  ⟨globalCount_of_check (by decide), by decide, fun o ho => by cases ho; decide,
    fun h => (h _ (List.mem_singleton_self _) 0x100
      (.mk (n := 1) [] rfl (by decide) List.nodup_nil (by simp) (by decide))).2 rfl,
    fun ⟨_, _, h⟩ => no_deletionN h⟩

/-- A root at count 1 whose only reference is its own slot. -/
def HS : LeanHeap := .ofList [(0x100, node 1 [0x100])]

theorem loopS : ∀ fuel, delLoop HS fuel (cnt₀ HS) 0x100 [] = none
  | 0 => rfl
  | fuel + 1 => by
    have : delLoop HS (fuel + 1) (cnt₀ HS) 0x100 [] =
        (delLoop HS fuel (cnt₀ HS) 0x100 []).map (0x100 :: ·) := rfl
    rw [this, loopS fuel]; rfl

/-- **The held reference** (`N₃`): held by no thread, the root's count is
its own slot's. The global count and the ledger premise hold and the root
is at its final drop, but it is not held, and no deletion exists: the
loop frees the root, its slot's drop queues it again, and it never ends. -/
theorem N₃ : GlobalCount HS (heldOf []) [] [] ∧ DropLedgerOK [] HS 0x100 ∧
    (∀ o, HS 0x100 = some o → decRef o.1.rc = none) ∧ ¬ 1 ≤ heldOf [] 0x100 ∧
    ¬ ∃ F H', Deletion HS 0x100 F H' :=
  ⟨globalCount_of_check (by decide), DropLedgerOK.nil _ _, fun o ho => by cases ho; decide, by decide,
    fun ⟨F, H', h⟩ => by
      obtain ⟨fuel, hf⟩ := h.lifo
      rw [show (fun c => ((HS c).map (·.1.rc)).getD 0) = cnt₀ HS from rfl, loopS] at hf
      cases hf⟩

/-- A root at count 2, held twice. -/
def HT : LeanHeap := .ofList [(0x100, node 2 [])]

/-- **The final drop** (`N₄`): the global count and the ledger premise hold
and the root is held, but one drop does not free it, and no deletion of
it exists. -/
theorem N₄ : GlobalCount HT (heldOf [(0x100, 2)]) [] [] ∧ DropLedgerOK [] HT 0x100 ∧
    1 ≤ heldOf [(0x100, 2)] 0x100 ∧ ¬ (∀ o, HT 0x100 = some o → decRef o.1.rc = none) ∧
    ¬ ∃ F H', Deletion HT 0x100 F H' :=
  ⟨globalCount_of_check (by decide), DropLedgerOK.nil _ _, by decide,
    fun h => by have := h _ rfl; revert this; decide,
    fun ⟨F, H', h⟩ => by
      have hF := h.head
      cases F with
      | nil => cases hF
      | cons x F =>
        simp only [List.head?_cons, Option.some.injEq] at hF
        subst hF
        obtain ⟨o, ho, hd⟩ := h.order 0 (by simp)
        simp only [List.getElem_cons_zero, List.take_zero] at ho hd
        rw [show HT 0x100 = some (node 2 []) from rfl] at ho
        cases ho
        revert hd; decide⟩

end LeanObjectModelTests.DropTotal
