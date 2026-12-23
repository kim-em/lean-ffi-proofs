/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnRuns

/-!
# The full-slot put's slot during its drop (REFST-PUTFULL)

The single-threaded `lean_st_ref_put` into a full slot runs `lean_dec` on
the old word before it stores the new one (io.cpp:1587-1591). The
adapter projects it as a take of the old word (the slot null), the
call's drop of it, and a put into the null slot (`RefOp.Words`). So the
projected drop runs on a heap whose ref `r` has a null slot, while the
execution's runs on one whose `r` still holds the old word.

REFST-PUTFULL's domain asks, for an old word that is an object (a scalar
one has no drop), that the drop not free `r` (`r ∉ F`). That excludes no
defined execution: a drop that freed `r` would leave `lean_st_ref_put`
storing into freed storage. On it the deletion is the same on both heaps:
the model's deletion loop (`delLoop`) reads only the bodies of the
objects it frees (`delLoop_reslot`), so a cycle through the old word back
to `r` ends at `r`, whose count the deletion only decrements, and the
deletion on the execution's heap is the projected one with `r`'s body put
back, its count the same (`Deletion.reslot`). A proved sufficient
condition for `r ∉ F`: `r` reachable from a reference counted outside the
heap besides the dropped one (`ext`: the receiver argument's own counted
reference, or, for a borrow derived from a parent's field, a counted
reference to the parent's chain), the dropped one counted
(`Deletion.keeps_reach`, `Deletion.reslot_held`). It is not necessary: a
parent kept only by its own edge keeps `r` with no such root
(`tests/LeanObjectModelTests/RefST.lean`, `PutCycleST.selfEdge`; the cycle
and the derived borrow are `PutCycleST`'s other fixtures). This is a
statement about the heap (`Deletion`), not the bytes, and about the drops
the model's deletion transcribes: those in `DropPre`'s domain, an encoded
heap's supported objects, whose deletion runs no finalizer and no task or
promise handling (object.cpp:417-425, `lean_del_core_other`), which
REFST-PUTFULL's domain asks (`RefOp.Words`).
-/

@[expose] public section

namespace LeanObjectModel

/-- **The deletion loop reads only the bodies of the objects it frees**:
on a heap whose object at `r`, which the loop does not free, has another
body, the loop runs the same. -/
theorem delLoop_reslot {H : LeanHeap} {r : Nat} {R₀ : Obj} :
    ∀ (fuel : Nat) (cnt : Nat → Int) (o : Nat) (todo F : List Nat), r ∉ F →
      delLoop H fuel cnt o todo = some F → delLoop (H.set r R₀) fuel cnt o todo = some F
  | 0, _, _, _, _, _, h => by simp [delLoop] at h
  | fuel + 1, cnt, o, todo, F, hr, h => by
    simp only [delLoop] at h ⊢
    cases hob : H o with
    | none => simp [hob] at h
    | some ob =>
      simp only [hob, bind, Option.bind] at h
      have hoF : o ∈ F := by
        split at h
        · cases h; exact List.mem_cons_self
        · obtain ⟨F', -, rfl⟩ := Option.map_eq_some_iff.mp h; exact List.mem_cons_self
      have hor : o ≠ r := fun e => hr (e ▸ hoF)
      have hset : (H.set r R₀) o = some ob := by simp [LeanHeap.set, hor, hob]
      simp only [hset, bind, Option.bind]
      generalize decChildren cnt todo (delRefs ob.2) = d at h ⊢
      obtain ⟨k, l⟩ := d
      cases l with
      | nil => exact h
      | cons o' rest =>
        simp only at h ⊢
        obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [delLoop_reslot fuel k o' rest F' (fun hm => hr (List.mem_cons_of_mem _ hm)) hF']
        rfl

/-- **A deletion that keeps `r` is the same with `r`'s body replaced**,
its header kept: the same objects freed, in the same order, every other
object as it was, and `r` left at the count the deletion gives it, with
the new body. -/
theorem Deletion.reslot {H H' : LeanHeap} {a r : Nat} {F : List Nat} {R R₀ : Obj}
    (hD : Deletion H a F H') (hrF : r ∉ F) (hr : H r = some R) (hR : R₀.1 = R.1) :
    ∃ rc', H' r = some ({ R.1 with rc := rc' }, R.2) ∧
      Deletion (H.set r R₀) a F (H'.set r ({ R₀.1 with rc := rc' }, R₀.2)) := by
  have hFr : ∀ c ∈ F, c ≠ r := fun c hc e => hrF (e ▸ hc)
  have hsetne : ∀ c, c ≠ r → (H.set r R₀) c = H c := fun c hc => by simp [LeanHeap.set, hc]
  have hE : ∀ S : List Nat, (∀ c ∈ S, c ≠ r) → ∀ c, edgesFrom (H.set r R₀) S c = edgesFrom H S c :=
    fun S hS c => edgesFrom_set_off hS c
  obtain ⟨rc', hdec, hH'⟩ := hD.survivors r R hr hrF
  refine ⟨rc', hH', hD.nodup, hD.head, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨fuel, hl⟩ := hD.lifo
    have hcnt : (fun c => (((H.set r R₀) c).map (·.1.rc)).getD 0) =
        (fun c => ((H c).map (·.1.rc)).getD 0) := by
      funext c
      by_cases e : c = r
      · subst e; simp [LeanHeap.set, hr, hR]
      · rw [hsetne c e]
    exact ⟨fuel, by rw [hcnt]; exact delLoop_reslot fuel _ a [] F hrF hl⟩
  · intro i hi
    obtain ⟨o, ho, hd⟩ := hD.order i hi
    refine ⟨o, by rw [hsetne _ (hFr _ (List.getElem_mem hi))]; exact ho, ?_⟩
    rwa [hE _ (fun c hc => hFr c (List.mem_of_mem_take hc))]
  · intro c hc; simp [LeanHeap.set, hFr c hc, hD.freed c hc]
  · intro c o hc hcF
    by_cases e : c = r
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc
      subst hc
      refine ⟨rc', ?_, by simp [LeanHeap.set]⟩
      rw [hE F hFr, hR]; exact hdec
    · obtain ⟨rc'', h1, h2⟩ := hD.survivors c o (by rwa [hsetne c e] at hc) hcF
      exact ⟨rc'', by rwa [hE F hFr], by simp [LeanHeap.set, e, h2]⟩
  · intro c hc
    by_cases e : c = r
    · subst e; simp [LeanHeap.set] at hc
    · simp only [LeanHeap.set, e, ite_false] at hc ⊢; exact hD.absent c hc

/-- **A drop keeps every object reachable from a reference held besides
the dropped one**: the root of the path is not freed (`keeps_held`), and
an object referred to by one the drop keeps is not exhausted, the
keeping object's edge being counted in its count and not among the
drops. This covers a borrow derived from a field of a kept parent. The
dropped reference is counted outside the heap (`1 ≤ ext a`). -/
theorem Deletion.keeps_reach {H H' : LeanHeap} {ext : Nat → Nat} {a r : Nat} {F : List Nat}
    (hS : RCSoundMT H ext) (hD : Deletion H a F H') (ha : 1 ≤ ext a)
    (hr : Reachable H (fun q => single a q < ext q) r) : r ∉ F := by
  induction hr with
  | root h => exact hD.keeps_held hS h
  | @edge b c o _ hb hm ih =>
    intro hc
    obtain ⟨oc, n, hoc, hn, hle⟩ := hD.count_le hc
    obtain ⟨S, hSup, hcount⟩ := hS
    have hn' := hcount c oc n hoc hn
    have hsub := edgesFrom_le_of_sub (H := H) (L := b :: F)
      (List.nodup_cons.mpr ⟨ih, hD.nodup⟩) hSup.1 (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hSup.2 x (by simp [hb])
        · obtain ⟨o', h'⟩ := hD.mem_live hx; exact hSup.2 x (by simp [h'])) c
    rw [edgesFrom_cons, hb] at hsub
    have hpos : 0 < o.2.refs.count c := List.count_pos_iff.mpr hm
    have hsa : single a c ≤ ext c := by
      by_cases e : c = a
      · subst e; simpa using ha
      · simp [single, e]
    simp only [Option.map_some, Option.getD_some] at hsub
    omega

/-- **The full-slot put's drop neither frees its ref nor reads its slot**
(REFST-PUTFULL): when the ref `r` is reachable from a reference held
outside the heap besides the dropped one (its own, as the receiver
argument counted in `ext`, or a chain to a parent's field for a derived
borrow), the deletion from the old word `a` on the projected heap
(`r`'s slot null, `R`) does not free `r`, even through a cycle back to
it, and it is the deletion on the heap with `r`'s body `R₀` (its slot
still holding the old word), with `r`'s body put back and its count the
same. -/
theorem Deletion.reslot_held {H H' : LeanHeap} {ext : Nat → Nat} {a r : Nat} {F : List Nat}
    {R R₀ : Obj} (hS : RCSoundMT H ext) (hD : Deletion H a F H') (ha : 1 ≤ ext a)
    (hq : Reachable H (fun q => single a q < ext q) r)
    (hr : H r = some R) (hR : R₀.1 = R.1) :
    r ∉ F ∧ ∃ rc', H' r = some ({ R.1 with rc := rc' }, R.2) ∧
      Deletion (H.set r R₀) a F (H'.set r ({ R₀.1 with rc := rc' }, R₀.2)) :=
  ⟨hD.keeps_reach hS ha hq, hD.reslot (hD.keeps_reach hS ha hq) hr hR⟩

end LeanObjectModel
