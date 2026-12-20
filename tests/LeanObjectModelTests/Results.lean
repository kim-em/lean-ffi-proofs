/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Results: `RCBalanced` with `produced`, and heap monotonicity
-/

namespace LeanObjectModelTests

open LeanObjectModel

/-! The count paths `incRefN_countStep` covers. -/

-- a single-threaded count past `INT_MAX` overflows into the stuck range
#guard rcKind (incRefN Layout.intMax 1) == .stuckSt
-- a multi-threaded count one above `LEAN_RC_STICKY` freezes
#guard rcKind (incRefN (Layout.rcSticky + 1) 1) == .mtFrozen
-- a frozen count skips the increment
#guard incRefN Layout.rcSticky 1 == Layout.rcSticky
-- `lean_inc_ref_huge_n`'s multi-threaded loop stops at `LEAN_RC_STICKY`
#guard rcKind (incRefN (-1) (2 ^ 31)) == .mtFrozen
#guard incRefN (-1) (Layout.rcIncMax + 1) == -(Layout.rcIncMax + 2 : Nat)

example : CountStep (rcKind Layout.intMax) (rcKind (incRefN Layout.intMax 1)) 1 :=
  incRefN_countStep (by unfold RcRange; decide) 1

example : CountStep (rcKind (-1)) (rcKind (incRefN (-1) (2 ^ 31))) (2 ^ 31 : Nat) :=
  incRefN_countStep (by unfold RcRange; decide) _

/-- `some b`, for a borrowed `ByteArray` argument `b`: `lean_inc(b)`, then
`lean_alloc_ctor(1, 1, 0)` with `b` as its field. The call produces only
the reference to the result, and the result represents `some x`, since
`b`'s representation survives the increment and the allocation (heap
monotonicity). -/
example {E : RuntimeEnv} {V V₁ V' : AllocView} {rd rd₁ rd' : ByteReader} {ext : Nat → Nat}
    {b p : Nat} {x : ByteArray} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (hx : LeanRepr.boxed V.heap x b)
    (hinc : IncEach (ctorObj 1 [b]).2.refs V rd V₁ rd₁)
    (ha : AllocCtor E 1 1 0 V₁ rd₁ (.ok (p, V', rd'))) :
    RCBalanced V.heap (V'.publish p (ctorObj 1 [b])).heap (fun _ => 0) (single p) ∧
      LeanRepr.boxed (V'.publish p (ctorObj 1 [b])).heap (some x) p := by
  obtain ⟨hb, hd, cap, hob, -⟩ := id hx
  have hlive : V.heap.Live b := by simp [LeanHeap.Live, hob]
  refine ⟨(ctorResult_of_inc_rcBalanced hV hS hinc ha (by simp [hlive])).1, b, ?_, ?_⟩
  · have hpub : (V'.publish p (ctorObj 1 [b])).heap p = some (ctorObj 1 [b]) := by
      simp [AllocView.publish]
    obtain ⟨⟨-, -, ⟨h0, h8, hlt⟩, -⟩, -⟩ := ha
    exact ⟨⟨h0, h8, by simp only [addrSpace, ctorSize, align8] at hlt; omega⟩, _, hpub, rfl, rfl⟩
  · -- the increment changes counts only, then the allocation adds an object
    have hV₁ := hV.incEach hinc
    obtain ⟨hp, hV'⟩ := AllocCtor.fresh hV₁ ha
    have hx₁ : LeanRepr.boxed V₁.heap x b :=
      LeanRepr.Local.frame (fun c _ => IncEach.sameShape hinc c) hx
    have hl₁ : V₁.heap.Live b := by
      have := IncEach.sameShape hinc b
      unfold SameShape at this; rw [hob] at this
      cases h : V₁.heap b <;> simp_all [LeanHeap.Live]
    have := LeanRepr.Local.publish (o := ctorObj 1 [b]) (V := V') (p := p)
      (by rw [hV']; exact hV₁.1.2.1) (by rw [hV']; exact fun _ => hl₁) (by rw [hV']; exact hp)
      (by rw [hV']; exact hx₁)
    exact this

end LeanObjectModelTests
