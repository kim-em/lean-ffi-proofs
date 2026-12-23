/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.GlobalInv

/-!
# Allocator-backed views for fixtures

`backedOf l`, the view of the finite heap `l` with one allocator block
per object, of the object's extent: every counted object of it is
allocator-backed (`backedOf_backed`, `heapBacked_of`), as the backed
rely step (`OtherStepB`) and what a restart carries (`RestartOK.backed`,
`RunOK.backed`) ask. `backedOf_wf` reduces the view's well-formedness at
`readerOf l` to checks a fixture discharges by `decide`.
-/

namespace LeanObjectModelTests.BackedFixture

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

/-- The view of `l`, each object with an allocator block of its extent. -/
def backedOf (l : List (Nat × Obj)) : AllocView :=
  ⟨.ofList l, [], l.map fun p => (p.1, p.2.extent)⟩

theorem backedOf_heap (l : List (Nat × Obj)) : (backedOf l).heap = .ofList l := rfl

/-- Each object of `backedOf l` is allocator-backed: its block of its
extent is a block of the view. -/
theorem backedOf_allocBacked {l : List (Nat × Obj)} {c : Nat} {o : Obj}
    (h : (backedOf l).heap c = some o) : AllocBacked (backedOf l) c o := by
  have hm : (c, o.extent) ∈ (backedOf l).blocks :=
    List.mem_map.mpr ⟨(c, o), mem_of_lookup (l := l) h, rfl⟩
  unfold AllocBacked
  split <;> first | exact ⟨_, hm⟩ | exact hm

theorem backedOf_backed (l : List (Nat × Obj)) : (backedOf l).Backed :=
  fun _ _ h _ => backedOf_allocBacked h

/-- A run state over `backedOf l` is `HeapBacked`. -/
theorem heapBacked_of {l : List (Nat × Obj)} {σ : RunState} (hV : σ.g.V = backedOf l) :
    HeapBacked σ := by
  unfold HeapBacked
  rw [hV]
  exact fun _ _ h _ => backedOf_allocBacked h

/-- **`backedOf l` is well formed at `readerOf l`**, given the addresses
distinct, the objects encodable apart (`HeapListOK`), and each block
holding its object, apart from the others, at an object address. -/
theorem backedOf_wf {A : AddrProfile} {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (hok : HeapListOK A l)
    (hkey : ∀ b ∈ (backedOf l).blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2) :
    (backedOf l).WF A (readerOf l) := by
  refine ⟨encodes_readerOf hnd hok, List.nodup_nil, (fun _ h => nomatch h), ?_, fun b hb => ?_,
    hok.readerOf_within⟩
  · show ((l.map fun p => (p.1, p.2.extent)).map (·.1)).Nodup
    rw [List.map_map]
    exact hnd
  · obtain ⟨k1, k2, k3⟩ := hkey b hb
    unfold AllocView.BlockOK
    refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
    · cases hH : LeanHeap.ofList l b.1 with
      | none => rw [hH] at k1; cases k1
      | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
    · simp [backedOf] at hq

end LeanObjectModelTests.BackedFixture
