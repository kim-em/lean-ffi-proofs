/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# The concurrent global invariant on small heaps

Non-vacuity of `GlobalCount`, with transfers in flight and a deletion in
progress, and runs of its step lemmas from such states back to
`RCSoundMT`. `globalCount_of_check` reduces `GlobalCount` of a finite
heap to a decidable check.
-/

namespace LeanObjectModelTests.GlobalInv

open LeanObjectModel

/-- References held by the threads, listed per address. -/
def heldOf (hl : List (Nat × Nat)) : Nat → Nat := fun a => (hl.lookup a).getD 0

theorem lookup_isSome_mem {β : Type} {l : List (Nat × β)} {a : Nat} (h : (l.lookup a).isSome) :
    a ∈ l.map (·.1) := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨b, v⟩ := p
    simp only [List.lookup] at h
    by_cases hab : a = b
    · simp [hab]
    · have : (a == b) = false := by simpa using hab
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_lookup {β : Type} {l : List (Nat × β)} {a : Nat} {v : β} (h : l.lookup a = some v) :
    (a, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨b, w⟩ := p
    simp only [List.lookup] at h
    by_cases hab : a = b
    · subst hab; simp at h; simp [h]
    · have : (a == b) = false := by simpa using hab
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- What `GlobalCount` asks of a finite heap, as a decidable check. -/
def Check (l : List (Nat × Obj)) (hl : List (Nat × Nat)) (L : List InFlight) (D : List Nat) : Prop :=
  (l.map (·.1)).Nodup ∧ D.Nodup ∧
  (∀ p ∈ l, p.1 ∉ D → (rawCount p.2.1.rc).all fun (n : Nat) => decide ((n : Int) =
    edgesFrom (.ofList l) (l.map (·.1)) p.1 + heldOf hl p.1 + ledgerAt L p.1)) ∧
  (∀ a ∈ D, (LeanHeap.ofList l a).isSome ∧
    (edgesFrom (.ofList l) (l.map (·.1)) a : Int) + heldOf hl a + ledgerAt L a = 0) ∧
  (∀ q ∈ hl, (LeanHeap.ofList l q.1).isSome) ∧
  (∀ x ∈ L, (LeanHeap.ofList l x.target).isSome) ∧
  (∀ x ∈ L, ∀ src ∈ x.src.toList, L.count (.stale src x.target) ≤
    ((LeanHeap.ofList l src).map fun o => o.2.refs.count x.target).getD 0)

instance (l : List (Nat × Obj)) (hl : List (Nat × Nat)) (L : List InFlight) (D : List Nat) :
    Decidable (Check l hl L D) := by
  unfold Check; exact inferInstance

theorem globalCount_of_check {l : List (Nat × Obj)} {hl : List (Nat × Nat)} {L : List InFlight}
    {D : List Nat} (h : Check l hl L D) : GlobalCount (.ofList l) (heldOf hl) L D := by
  obtain ⟨hnd, hD, hc, hdel, hheld, ht, hst⟩ := h
  refine ⟨l.map (·.1), ⟨hnd, fun a ha => lookup_isSome_mem ha⟩, fun a o n ha haD hn => ?_, hD,
    hdel, fun a ha => ?_, ht, fun src a => ?_⟩
  · have := hc (a, o) (mem_of_lookup ha) haD
    simp only [hn, Option.all_some, decide_eq_true_eq] at this; exact this
  · cases hq : hl.lookup a with
    | none => simp [heldOf, hq]
    | some v =>
      have := hheld (a, v) (mem_of_lookup hq)
      simp only [LeanHeap.ofList] at this ha; rw [ha] at this; cases this
  · by_cases hm : InFlight.stale src a ∈ L
    · exact hst _ hm src (by simp [InFlight.src])
    · rw [List.count_eq_zero_of_not_mem hm]; exact Nat.zero_le _

/-! ## A transfer in flight -/

/-- `lean_copy_expand_array` of a shared array `A` (at 32) paused after
writing its element `c` (at 64, multi-threaded with count 1, the one
reference from `A`) into the fresh result `R` (at 16), before the
increment. The thread holds `A` and `R`. -/
def l₁ : List (Nat × Obj) :=
  [(16, (⟨1, 0, 0, 0⟩, .array 1 [64])), (32, (⟨1, 0, 0, 0⟩, .array 1 [64])),
    (64, (⟨-1, 0, 0, 0⟩, .ctor [] []))]

def hl₁ : List (Nat × Nat) := [(16, 1), (32, 1)]

/-- The paused state satisfies the invariant, with an `incPending` entry. -/
theorem paused : GlobalCount (.ofList l₁) (heldOf hl₁) [.incPending 64] [] :=
  globalCount_of_check (by decide)

/-- Without the entry it does not: the count is behind the edges. -/
example : ¬ GlobalCount (.ofList l₁) (heldOf hl₁) [] [] := by
  rintro ⟨S, hS, hc, -⟩
  have := hc 64 _ 1 rfl (by simp) (by decide)
  rw [edgesFrom_support hS ⟨by decide, fun a ha => lookup_isSome_mem (l := l₁) ha⟩] at this
  revert this; decide

/-- Nor does `RCSoundMT`, which assumes no transfer in flight. -/
example : ¬ RCSoundMT (.ofList l₁) (heldOf hl₁) := by
  rintro ⟨S, hS, hb⟩
  have := hb 64 _ 1 rfl (by decide)
  rw [edgesFrom_support hS ⟨by decide, fun a ha => lookup_isSome_mem (l := l₁) ha⟩] at this
  revert this; decide

/-- Once the increment commits (`GlobalCount.commitInc`), the ledger is
empty and the counts are sound again. -/
example : RCSoundMT ((LeanHeap.ofList l₁).setRc 64 (incRefN (-1) 1)) (heldOf hl₁) := by
  have h := paused.commitInc (a := 64) (o := (⟨-1, 0, 0, 0⟩, .ctor [] [])) rfl (by simp)
    (by unfold RcRange; decide) (by simp)
  have e : ([InFlight.incPending 64].erase (.incPending 64) ++
      List.replicate (incSkipped (-1) 1) (.skippedInc 64)) = [] := by decide
  rw [e] at h
  exact h.rcSoundMT_nil

/-! ## A deletion in progress -/

/-- The object `P` (at 16) is being deleted: its last reference is gone
and its header is the worklist's. Its child `c` (at 64, single-threaded
with count 2) is also referenced by `Q` (at 32), which a thread holds. -/
def l₂ : List (Nat × Obj) :=
  [(16, (⟨0, 0, 1, 0⟩, .ctor [64] [])), (32, (⟨1, 0, 1, 0⟩, .ctor [64] [])),
    (64, (⟨2, 0, 0, 0⟩, .ctor [] []))]

def hl₂ : List (Nat × Nat) := [(32, 1)]

theorem deleting : GlobalCount (.ofList l₂) (heldOf hl₂) [] [16] :=
  globalCount_of_check (by decide)

/-- An object whose references are not all gone cannot be in deletion. -/
example : ¬ GlobalCount (.ofList l₂) (heldOf hl₂) [] [16, 32] := by
  rintro ⟨S, hS, -, -, hD, -⟩
  have := (hD 32 (by simp)).2
  rw [edgesFrom_support hS ⟨by decide, fun a ha => lookup_isSome_mem (l := l₂) ha⟩] at this
  revert this; decide

/-- `lean_del_core` drops `P`'s child, `c`'s decrement commits, and `P`
is freed: nothing is being deleted, the ledger is empty, and the counts
are sound. -/
example : RCSoundMT ((((LeanHeap.ofList l₂)).setRc 64 1).erase 16) (heldOf hl₂) := by
  -- the drop of the edge `P → c`: `stale`, with the decrement pending
  have h₁ := deleting.releaseEdge (p := 16) (c := 64) (op := (⟨0, 0, 1, 0⟩, .ctor [64] [])) rfl
    (by decide) (by decide) (.decPending 64) rfl rfl
  -- the decrement commits: 2 → 1
  have h₂ := h₁.commitDec (a := 64) (o := (⟨2, 0, 0, 0⟩, .ctor [] [])) (r := 1) (m := 1) rfl
    (by simp) (by simp) (by decide) (by decide)
  have e₂ : [InFlight.decPending 64, .stale 16 64].erase (.decPending 64) = [.stale 16 64] := by
    decide
  rw [e₂] at h₂
  -- `P` is freed, its stale edge with it
  have h₃ := h₂.free (p := 16) (op := (⟨0, 0, 1, 0⟩, .ctor [64] [])) (by simp) rfl
    (by decide) (fun c => by
      have hr : (ObjBody.ctor [64] []).refs = [64] := by decide
      show List.count (InFlight.stale 16 c) [.stale 16 64] = List.count c (ObjBody.ctor [64] []).refs
      rw [hr]
      by_cases hc : c = 64
      · subst hc; decide
      · simp [Ne.symm hc])
  have e₃ : ([InFlight.stale 16 64].filter fun x => x.src ≠ some 16) = [] := by decide
  have e₄ : [16].erase 16 = [] := rfl
  rw [e₃, e₄] at h₃
  exact h₃.rcSoundMT_nil

/-! ## A drop skipped at a sticky count -/

/-- A multi-threaded object at `LEAN_RC_STICKY_DROP`, in the sticky-drop
band, after a drop that wrote nothing: the count is one ahead of the
references the threads hold, a `skippedDrop` entry. -/
def l₃ : List (Nat × Obj) := [(16, (⟨Layout.rcStickyDrop, 0, 0, 0⟩, .ctor [] []))]

example : GlobalCount (.ofList l₃) (heldOf [(16, Int.toNat (-Layout.rcStickyDrop) - 1)])
    [.skippedDrop 16] [] :=
  globalCount_of_check (by decide)

end LeanObjectModelTests.GlobalInv
