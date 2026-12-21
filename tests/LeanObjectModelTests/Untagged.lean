/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Why the reader must be untagged

The counterexample behind the untagged-address premise
(`LeanObjectModel/Untagged.lean`, docs/TRUST.md): a flat projection of
AArch64 memory under Top Byte Ignore (`tbi`), where the byte at `x` is
the byte at `x` with bits 56-63 cleared. It encodes one boxed `UInt64`
at `8` and its alias at `8 + 2 ^ 56`, a well-formed view (`wf`), and
`lean_inc(8)` has no return the contract allows whose reader is such a
projection (`inc_rejects_tbi`): the contract keeps the alias's count
byte while the hardware changes it. The reader is not untagged
(`tbi_not_untagged`), so the premise excludes it; the reader of the
heap without the alias is untagged (`rd0_untagged`).
-/

open LeanObjectModel

namespace LeanObjectModelTests.Untagged

/-- A flat projection of memory under Top Byte Ignore. -/
def tbi (rd : ByteReader) : ByteReader := fun x => if x < 2 ^ 64 then rd (x % 2 ^ 56) else none

def o : Obj := boxObj 7
def l : List (Nat × Obj) := [(8, o), (8 + 2 ^ 56, o)]
def rd0 : ByteReader := readerOf [(8, o)]
def V : AllocView := AllocView.ofHeap (.ofList l)

theorem enc : EncodesList l (tbi rd0) := by decide

theorem wf : V.WF (tbi rd0) := by
  refine ⟨(encodes_ofList_iff (by decide) _).mpr enc, ?_, ?_, ?_, ?_⟩ <;> simp [V, AllocView.ofHeap]

/-- Every return of `lean_inc(8)` the contract allows has a reader that
no memory under Top Byte Ignore projects to. -/
theorem inc_rejects_tbi (V' : AllocView) (rd' : ByteReader) (h : Inc 8 V (tbi rd0) (.ok (V', rd'))) :
    ¬ ∃ rd1, rd' = tbi rd1 := by
  rintro ⟨rd1, rfl⟩
  have hnot : ¬ IsScalar 8 := by decide
  simp only [Inc, hnot, ite_false] at h
  have hal := RcUpdate.alias_unchanged h
  obtain ⟨o', ho', _, _, hb⟩ := h
  have ho : o' = o := by simp [V, AllocView.ofHeap, LeanHeap.ofList, l] at ho'; exact ho'.symm
  subst ho
  have h0 := hb 0 (by decide)
  have : (8 + 2 ^ 56) % 2 ^ 56 = 8 := by decide
  have c1 : (8 : Nat) < 2 ^ 64 := by decide
  have c2 : (8 + 2 ^ 56 : Nat) < 2 ^ 64 := by decide
  simp only [tbi, this, c1, c2, ite_true, Nat.add_zero] at hal h0
  rw [h0] at hal
  revert hal; decide

/-- The premise excludes the projection. -/
theorem tbi_not_untagged : ¬ (tbi rd0).Untagged := fun hu => by
  have h := hu (8 + 2 ^ 56) (Obj.encode o)[0]! (by decide)
  revert h; decide

/-- The reader of the heap without the alias is untagged. -/
theorem rd0_untagged : rd0.Untagged := by
  intro x b hx
  simp only [rd0, readerOf] at hx
  split at hx
  · rename_i q hq
    have hp := List.find?_some hq
    have hm := List.mem_of_find?_eq_some hq
    simp only [decide_eq_true_eq] at hp
    simp only [List.mem_singleton] at hm
    subst hm
    have : (Obj.encode o).length = 16 := by decide
    simp only [this] at hp
    simp only [untaggedBound]; omega
  · simp at hx

/-- The zero-size reservation is bounded too: under an untagged
environment `mi_malloc(0)` cannot reserve at `2 ^ 48` (before
`RuntimeEnv.Reserve`, its reserved arm took no grant, so it could). -/
theorem miMalloc_zero_not_high (E : RuntimeEnv) (hE : E.Untagged) (rd rd' : ByteReader)
    (V' : AllocView) : ¬ MiMalloc E 0 (.ofHeap .empty) rd (.ok (2 ^ 48, V', rd')) := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hr, -⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · have := hE.2 _ _ hr
    simp [untaggedBound, miMallocExtent, Layout.miMinBlock] at this

end LeanObjectModelTests.Untagged
