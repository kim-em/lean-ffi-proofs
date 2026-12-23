/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# A ref exchange's obligations, discharged for a fixture (`RefSwapSupport.lean`)

Test support shared by the fixtures whose code exchanges a word into a
multi-threaded ref (`IRun.refSwap`), under a policy that protects
nothing: `ApplyRefSetWalk.lean` (`Ref.set g v` after its walking mark)
and `OwnForceLent.lean` (a closure that stores the cell holding its own
thunk into a captured ref). The lift asks the exchange's `RefSwapOK` at
the state the exchange starts from; for a one-word store it is the ref
shared (`rc ≤ 0`), every object the new word reaches shared and
unmarked, the policy kept (vacuously: nothing protected), and the
lender-slot clause, which each fixture discharges its own way (from the
discipline, `Discipline.refSwap_notLender`, or from the segment,
`MarkSegmentP.pendOff`) and passes in.
-/

namespace LeanObjectModelTests.RefSwapSupport

open LeanObjectModel

/-- The references of a one-word ref body are among that word. -/
theorem ref_refs_word {size v y : Nat} (hy : 0 < (ObjBody.sealed .ref size [v]).refs.count y) : y = v := by
  have h := List.count_pos_iff.mp hy
  simp only [ObjBody.refs, List.mem_filter, List.mem_singleton] at h
  exact h.1

/-- **A one-word exchange into a shared ref, under a policy that protects
nothing, is `RefSwapOK`** when every object the new word `v` reaches is
shared and unmarked (`hv`), given the lender-slot clause (`hlend`). -/
theorem refSwapOK_word {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {g : GState} {x size v : Nat}
    {hdr : ObjHdr} {w : List Nat} (hrc : hdr.rc ≤ 0) (hQ : ∀ a, ¬ Q a)
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hv : ∀ z, OwnedReach g.V.heap g.L (fun _ => True) (· = v) z →
      ∃ oz, g.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ ¬ g.Marked z)
    (hlend : ObjBody.sealed .ref size [v] ≠ ObjBody.sealed .ref size w → ∀ op ∈ g.pend, x ∉ op.nodes) :
    RefSwapOK Ψ Q hf (fun y => (ObjBody.sealed .ref size [v]).refs.count y) g x
      (hdr, .sealed .ref size w) (.sealed .ref size [v]) := by
  refine ⟨⟨size, w, rfl⟩, hrc, fun y z hy hr => ?_, fun P R hm a _ hP => ?_, hlend⟩
  · obtain rfl := ref_refs_word hy
    exact hv z hr
  · rcases List.mem_cons.mp hm with e | hm
    · cases e; exact (hQ a hP).elim
    · exact (hΨ P R hm a hP).elim

/-- **What a set closed under owning edges reaches stays in it**: the
reach premise of `refSwapOK_word` for a new word `v` in a list `S` of
objects, each present, shared and unmarked, whose references are in
`S`. -/
theorem reach_closed {g : GState} {v : Nat} (S : List Nat) (hv : v ∈ S)
    (hS : ∀ z ∈ S, ∃ oz, g.V.heap z = some oz ∧ (∀ y ∈ oz.2.refs, y ∈ S) ∧
      isUnshared oz.1.rc = false ∧ ¬ g.Marked z) :
    ∀ z, OwnedReach g.V.heap g.L (fun _ => True) (· = v) z →
      ∃ oz, g.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ ¬ g.Marked z := by
  intro z hz
  have hm : z ∈ S := by
    induction hz with
    | root e => rw [show _ = v from e]; exact hv
    | edge _ hy hlt _ ih =>
      obtain ⟨oz, hoz, hcl, -⟩ := hS _ ih
      rw [hoz] at hy
      cases hy
      exact hcl _ (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
  obtain ⟨oz, h1, -, h3, h4⟩ := hS z hm
  exact ⟨oz, h1, h3, h4⟩

/-- **What a leaf reaches is itself**: `reach_closed` at `[v]`, for a
new word of no field, shared and unmarked. -/
theorem reach_leaf {g : GState} {v : Nat} {ov : Obj} (hv : g.V.heap v = some ov) (hr : ov.2.refs = [])
    (hs : isUnshared ov.1.rc = false) (hm : ¬ g.Marked v) :
    ∀ z, OwnedReach g.V.heap g.L (fun _ => True) (· = v) z →
      ∃ oz, g.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ ¬ g.Marked z :=
  reach_closed [v] List.mem_cons_self fun z hz => by
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨ov, hv, fun y hy => (by rw [hr] at hy; cases hy), hs, hm⟩

end LeanObjectModelTests.RefSwapSupport
