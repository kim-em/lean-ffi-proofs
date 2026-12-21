/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.DropGlobal
import LeanObjectModelTests.ArrayGlobal

/-!
# The exact skip specifications, on small heaps

The step lemmas used to state the skips a drop, a copy or an
`ensure_exclusive` records only by kind, so a fabricated pair
`[.skippedInc c, .skippedDrop c]`, which cancels in `GlobalInv`, was
admitted beside the real ones. These tests pin the exact specifications
(`RelySkips.lean`) on the fixtures of the drop's and the array copy's
tests, and on the round-2 reproducer:
- the drop of `DropGlobal`'s tests (`P` freed, the box and `c`
  decremented) and the shared array copy of `ArrayGlobal`'s tests
  (`run₄`) each have a skip list meeting the specification, with the
  invariant after the step, and the specification rejects that list
  with the pair added;
- `lean_ensure_exclusive_array` of an empty array at count 1, held once,
  returned as is, admits only `[]`, while `GlobalInv` admits the pair;
- the pair breaks `StaleOnly` where the real ledger has it: on the box
  after the drop, whose real ledger the specification shows has no
  entry about it, and on the exclusive array, which a further
  `ensure_exclusive` would then no longer find exclusive.
-/

namespace LeanObjectModelTests.RelySkips

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- The address profile these tests are stated at, as the fixtures'
(`aarch64_va48`). -/
private abbrev A : AddrProfile := .aarch64_va48

/-- The fabricated pair: a skipped increment and a skipped drop of `c`,
which cancel in the ledger. -/
def fake (c : Nat) : List InFlight := [.skippedInc c, .skippedDrop c]

theorem fake_ne_nil (c : Nat) : fake c ≠ [] := by simp [fake]

/-- `GlobalCount` admits the pair on a live object not being deleted:
it cancels on every count, and is about no unreferenced object. -/
theorem globalCount_append_fake {H : LeanHeap} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} {c : Nat} (h : GlobalCount H held L D) (hc : (H c).isSome) (hcD : c ∉ D) :
    GlobalCount H held (L ++ fake c) D := by
  refine h.ledger (fun c' => ?_) (fun c' hc' hU => ?_) (fun src c' => ?_)
  · have h0 : ledgerAt (fake c) c' = 0 := by
      simp only [fake, ledgerAt_cons, ledgerAt_nil, InFlight.target, InFlight.weight]
      by_cases e : c = c' <;> simp [e]
    rw [ledgerAt_append, h0, Int.add_zero]
  · have hne : c ≠ c' := fun e => by
      subst e; rcases hc' with hc' | hc'
      · exact hcD hc'
      · rw [hc'] at hc; cases hc
    exact hU.append_ne (fun x hx => by
      simp only [fake, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact hne) rfl
  · rw [List.count_append, List.count_eq_zero_of_not_mem (l := fake c) (by simp [fake]),
      Nat.add_zero]
    exact h.stale_le src c'

/-- The pair is about `c` and not `stale`: no ledger containing it has
`StaleOnly` at `c`. -/
theorem not_staleOnly_fake (L : List InFlight) (c : Nat) : ¬ StaleOnly (L ++ fake c) c :=
  fun h => by
    have := h (.skippedInc c) (by simp [fake]) rfl
    simp [InFlight.src] at this

/-! ## A drop -/

namespace Drop

open LeanObjectModelTests.DropGlobal

/-- The real drop's skip list meets `DropSkips`, with the invariant after
it, and the specification rejects it with the pair added, on any object. -/
example : ∃ L₂, DropSkips V.heap V'.heap 0x400 L₂ ∧
    GlobalInv V' (fun c => heldOf hl c - single 0x400 c) (L ++ L₂) [] ∧
    ∀ c, ¬ DropSkips V.heap V'.heap 0x400 (L₂ ++ fake c) := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨L₂, hS, -, hG, -⟩ := (pre hV).decRef_skips (drop rd)
  exact ⟨L₂, hS, hG, fun c h => fake_ne_nil c (hS.append_eq_nil h)⟩

/-- The deletion skips no drop of the box: its count is tracked. -/
theorem box_skipped : deletionSkipped V.heap [0x400] 0x40 = 0 := by decide

/-- Every skip list `DropSkips` admits for the drop has no entry about
the box, so the ledger after the drop has `StaleOnly` at the box (count
1, held once: exclusive for its holder); with the pair added it does
not, though `GlobalInv` still holds then. -/
example : ∃ (rd : ByteReader) (L₂ : List InFlight), DecRef 0x400 V rd (.ok (V', rd' rd)) ∧ DropSkips V.heap V'.heap 0x400 L₂ ∧
    StaleOnly (L ++ L₂) 0x40 ∧ ¬ StaleOnly (L ++ L₂ ++ fake 0x40) 0x40 ∧
    GlobalInv V' (fun c => heldOf hl c - single 0x400 c) (L ++ L₂ ++ fake 0x40) [] := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨L₂, hS, -, hG, -⟩ := (pre hV).decRef_skips (drop rd)
  have hcount : L₂.count (.skippedDrop 0x40) = 0 := by
    rw [hS.count_eq del, box_skipped]
  have hst : StaleOnly (L ++ L₂) 0x40 := fun x hx hxa => by
    rcases List.mem_append.mp hx with hx | hx
    · simp only [L, List.mem_singleton] at hx; subst hx; cases hxa
    · obtain ⟨c, rfl⟩ := hS.mem hx
      simp only [InFlight.target] at hxa; subst hxa
      exact absurd (List.count_pos_iff.mpr hx) (by omega)
  have hbox : V'.heap 0x40 = some (DropGlobal.box 1) := rfl
  exact ⟨rd, L₂, drop rd, hS, hst, not_staleOnly_fake _ _,
    ⟨globalCount_append_fake hG.1 (by simp [hbox]) (by simp), fun _ h => by cases h⟩⟩

end Drop

/-! ## A shared array copy -/

namespace Copy

open LeanObjectModelTests.ArrayGlobal

/-- The shared copy of `ArrayGlobal`'s tests (`run₄`: the element
incremented, then `A₄` dropped and freed): its skip list meets
`CopyArraySkips`, with the invariant after it, and the specification
rejects it with the pair added, on any object. -/
example : ∃ L₂, CopyArraySkips V₄.heap V₄'.heap 0x500 0xa00 L₂ ∧
    GlobalInv V₄' (fun c => heldOf hl₄ c + single 0xa00 c - single 0x500 c) ([] ++ L₂) [] ∧
    ∀ c, ¬ CopyArraySkips V₄.heap V₄'.heap 0x500 0xa00 (L₂ ++ fake c) := by
  obtain ⟨rd, hV⟩ := wf₄
  obtain ⟨-, -, -, -, -, -, L₂, hS, -, -, hG, -⟩ := copyPre₄.copy_skips
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    run₄
  exact ⟨L₂, hS, hG, fun c h => fake_ne_nil c (hS.append_eq_nil h)⟩

end Copy

/-! ## The round-2 reproducer: an exclusive `ensure_exclusive` -/

namespace Ensure

/-- An empty array at the single-threaded count 1. -/
def arr0 : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 0 [])

def l : List (Nat × Obj) := [(0x500, arr0)]

def V : AllocView := ⟨.ofList l, [], [(0x500, 24)]⟩

/-- One reference to it, the invocation's. -/
def hl : List (Nat × Nat) := [(0x500, 1)]

theorem heap_a : V.heap 0x500 = some arr0 := rfl

theorem inv : GlobalInv V (heldOf hl) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem wf : ∃ rd, V.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

theorem pre {rd : ByteReader} (hV : V.WF A rd) :
    ArrayEnsureExclusivePreGlobal A (heldOf hl) (heldOf hl) [] [] 0x500 V rd :=
  ⟨inv, fun _ => Nat.le_refl _, by decide, _, _, _, heap_a,
    fun _ => ⟨StaleOnly.nil _, by decide, (hV.1.objAt heap_a).rcBytes⟩, fun h => absurd rfl h⟩

/-- `lean_ensure_exclusive_array` returns the array as is. -/
theorem run (rd : ByteReader) : ArrayEnsureExclusive ArrayGlobal.anyFresh 0x500 V rd (.ok (0x500, V, rd)) :=
  ⟨arr0, heap_a, by simp [arr0]⟩

/-- The exclusive path admits only `[]`. -/
theorem only_nil (L₂ : List InFlight) : CopyArraySkips V.heap V.heap 0x500 0x500 L₂ ↔ L₂ = [] :=
  ⟨fun ⟨oa, ha, h1, _⟩ => by rw [heap_a] at ha; cases ha; exact h1 rfl,
    fun e => ⟨arr0, heap_a, fun _ => e, fun h => absurd rfl h⟩⟩

/-- The step lemma gives `[]` here; the pair is rejected by the
specification, but kept by `GlobalInv`, and breaks `StaleOnly` at the
array, which the real ledger has: a second `ensure_exclusive` of it,
whose domain asks `StaleOnly` of an exclusive argument, would be out of
its domain after the pair. -/
example : ∃ (rd : ByteReader) (L₂ : List InFlight), CopyArraySkips V.heap V.heap 0x500 0x500 L₂ ∧ L₂ = [] ∧
    GlobalInv V (fun c => heldOf hl c + single 0x500 c - single 0x500 c) ([] ++ L₂) [] ∧
    ¬ CopyArraySkips V.heap V.heap 0x500 0x500 (fake 0x500) ∧
    GlobalInv V (heldOf hl) ([] ++ fake 0x500) [] ∧
    StaleOnly ([] ++ L₂) 0x500 ∧ ¬ StaleOnly ([] ++ fake 0x500) 0x500 ∧
    ArrayEnsureExclusivePreGlobal A (heldOf hl) (heldOf hl) [] [] 0x500 V rd ∧
    ¬ ArrayEnsureExclusivePreGlobal A (heldOf hl) (heldOf hl) ([] ++ fake 0x500) [] 0x500 V rd := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨L₂, hS, -, hG, -⟩ := (pre hV).facts_skips
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (run rd)
  have e : L₂ = [] := (only_nil L₂).mp hS
  subst e
  refine ⟨rd, [], hS, rfl, hG, fun h => fake_ne_nil _ ((only_nil _).mp h),
    ⟨globalCount_append_fake inv.1 (by simp [heap_a]) (by simp), fun _ h => by cases h⟩, StaleOnly.nil _,
    not_staleOnly_fake [] _, pre hV, fun h => ?_⟩
  obtain ⟨-, -, -, hdr, cap, elems, ha, hx, -⟩ := h
  rw [heap_a] at ha; cases ha
  exact not_staleOnly_fake [] _ (hx rfl).1

end Ensure

end LeanObjectModelTests.RelySkips
