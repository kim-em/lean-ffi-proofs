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

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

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

/-- `IncEach` produces no reference to a word with no object: the
produced ledger is zero at 8, which holds none. -/
example {V V' : AllocView} {rd rd' : ByteReader} (hV : V.WF A rd) (h8 : V.heap 8 = none)
    (h : IncEach [8] V rd V' rd') : RCBalanced V.heap V'.heap (fun _ => 0) (fun _ => 0) := by
  have e : (fun c => if (V.heap c).isSome then [8].count c else 0) = fun _ => 0 := by
    funext c
    by_cases hc : c = 8
    · subst hc; simp [h8]
    · simp [Ne.symm hc]
  have := (IncEach.rcBalanced hV h).1
  rw [e] at this; exact this

/-- `some b`, for a borrowed `ByteArray` argument `b`: `lean_inc(b)`, then
`lean_alloc_ctor(1, 1, 0)` with `b` as its field. The call produces only
the reference to the result, and the result represents `some x`, since
`b`'s representation survives the increment and the allocation (heap
monotonicity). -/
example {E : RuntimeEnv A} {V V₁ V' : AllocView} {rd rd₁ rd' : ByteReader}
    {b p : Nat} {x : ByteArray} (hV : V.WF A rd)
    (hx : LeanRepr.boxed V.heap x b)
    (hinc : IncEach (ctorObj 1 [b]).2.refs V rd V₁ rd₁)
    (ha : AllocCtor E 1 1 0 V₁ rd₁ (.ok (p, V', rd'))) :
    RCBalanced V.heap (V'.publish p (ctorObj 1 [b])).heap (fun _ => 0) (single p) ∧
      LeanRepr.boxed (V'.publish p (ctorObj 1 [b])).heap (some x) p := by
  obtain ⟨hb, hd, cap, hob, -⟩ := id hx
  have hlive : V.heap.Live b := by simp [LeanHeap.Live, hob]
  obtain ⟨hB, hsh, -⟩ := ctorResult_of_inc_rcBalanced hV hinc ha (by decide) (by simp [Layout.maxCtorNumObjs]) (by simp [hlive])
  refine ⟨hB, b, ?_, ?_⟩
  · have hpub : (V'.publish p (ctorObj 1 [b])).heap p = some (ctorObj 1 [b]) := by
      simp [AllocView.publish]
    obtain ⟨⟨-, -, ⟨h0, h8, hlt⟩, -⟩, -⟩ := ha (by decide)
    exact ⟨⟨h0, h8, by have := A.top_le; simp only [ctorSize, align8] at hlt; (try simp only [addrSpace]); omega⟩, _, hpub, rfl, rfl⟩
  · -- every object of the input keeps its shape (heap monotonicity)
    exact LeanRepr.Local.mono hV.1.2.1 (fun _ => hlive) hsh hx

end LeanObjectModelTests
