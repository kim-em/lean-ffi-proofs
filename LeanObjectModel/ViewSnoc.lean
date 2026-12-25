/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.View

/-!
# `HeapListOK` of a list with one more object

A list of objects that passes `HeapListOK`'s checks passes them with one
more object appended in a block of its own (`HeapListOK.snoc`), so a
test can check a heap image object by object, without deciding it whole.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

theorem lookup_append_isSome {l l' : List (Nat × Obj)} {r : Nat} :
    ((l ++ l').lookup r).isSome = ((l.lookup r).isSome || (l'.lookup r).isSome) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨k, o⟩ := q
    simp only [List.cons_append, List.lookup]
    split <;> simp_all

/-- **A list that passes the checks still passes them with one more
object** in a block of its own: the object's own checks, its references
to it or to the list, and its extent apart from every other block's. -/
theorem HeapListOK.snoc {l : List (Nat × Obj)} {p : Nat} {o : Obj} (h : HeapListOK A l)
    (hok : ObjAddrOK A p o.extent) (hwf : o.WF) (hen : o.Encodable)
    (hrefs : ∀ r ∈ o.2.refs, r = p ∨ (l.lookup r).isSome)
    (hdis : ∀ q ∈ l, q.1 ≠ p → q.1 + q.2.extent ≤ p ∨ p + o.extent ≤ q.1) :
    HeapListOK A (l ++ [(p, o)]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun q hq => ?_, fun q hq r hr => ?_, fun q hq q' hq' hne => ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact h1 q hq
    · obtain rfl := List.mem_singleton.1 hq
      exact ⟨hok, hwf, hen⟩
  · rw [lookup_append_isSome]
    rcases List.mem_append.1 hq with hq | hq
    · simp [h2 q hq r hr]
    · obtain rfl := List.mem_singleton.1 hq
      rcases hrefs r hr with rfl | hr'
      · simp [List.lookup]
      · simp [hr']
  · rcases List.mem_append.1 hq with hq | hq <;> rcases List.mem_append.1 hq' with hq' | hq'
    · exact h3 q hq q' hq' hne
    · obtain rfl := List.mem_singleton.1 hq'
      exact hdis q hq hne
    · obtain rfl := List.mem_singleton.1 hq
      exact (hdis q' hq' (Ne.symm hne)).symm
    · obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hq'
      exact absurd rfl hne

end LeanObjectModel
