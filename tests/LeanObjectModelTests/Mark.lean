/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# The marking helpers and the headroom bound on small heaps

Non-vacuity of the marking contracts and of their facts' hypotheses: a
`lean_mark_mt` return from a heap in its domain (`MarkMtPre`), which
keeps the global invariant and leaves exact multi-threaded counts, and
stops at a multi-threaded child; a `lean_mark_persistent` return, after
which no drop frees what it marked. And of `Headroom`: states with
increments and drops in flight, at a live and at a frozen count, whose
commits it bounds.
-/

namespace LeanObjectModelTests.Mark

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- `R` (`0x100`, single-threaded, its one reference held) refers to `C`
(`0x200`, single-threaded, the one reference from `R`) and to `S`
(`0x300`, multi-threaded at `-2`: the edge from `R` and another thread's
reference). -/
def l : List (Nat × Obj) :=
  [(0x100, (⟨1, 24, 2, 0⟩, .ctor [0x200, 0x300] [])),
    (0x200, (⟨1, 8, 0, 0⟩, .ctor [] [])),
    (0x300, (⟨-2, 8, 0, 0⟩, .ctor [] []))]

def hl : List (Nat × Nat) := [(0x100, 1), (0x300, 1)]

def V : AllocView := .ofHeap (.ofList l)

theorem mem_of_heap {c : Nat} {o : Obj} (h : V.heap c = some o) : (c, o) ∈ l := mem_of_lookup h

theorem before : GlobalInv V (heldOf hl) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

/-- `lean_mark_mt` from `R` marks `R` and `C`, and stops at `S`, which is
shared already. -/
theorem markSetMt : MarkSet isUnshared V.heap 0x100 [0x100, 0x200] where
  nodup := by decide
  sound := by
    intro c hc
    have hr : MarkReach isUnshared V.heap 0x100 0x100 := .root rfl (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hr
    · exact .child hr rfl (by decide) rfl (by decide)
  root := fun _ _ _ => by decide
  closed := by
    intro c hc o ho b hb ob hob hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have h1 := mem_of_heap ho
    rcases hc with rfl | rfl <;> simp [l] at h1 <;> subst h1
    · have hb' : b = 0x200 ∨ b = 0x300 := by simpa [ObjBody.refs, ObjBody.fields, IsScalar] using hb
      rcases hb' with rfl | rfl
      · decide
      · have h2 := mem_of_heap hob
        simp [l] at h2; subst h2
        revert hp; decide
    · simp [ObjBody.refs, ObjBody.fields] at hb

/-- `R` and `C` are in `lean_mark_mt`'s domain: their pushes fit, and
their counts are exact and negate above the sticky band. -/
theorem pre : MarkMtPre (heldOf hl) 0x100 V := by
  have hS : Support V.heap [0x100, 0x200, 0x300] :=
    ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩
  refine ⟨⟨.inr rfl, fun M hM => ⟨?_, fun c hc o ho sz fs => ?_⟩⟩, _, hS, fun M hM c hc o ho => ?_⟩
  · exact MarkFits.of_perm (markSetMt.perm hM) (by unfold MarkFits; decide)
  · have hc' := (markSetMt.mem_iff hM c).mpr hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    have h1 := mem_of_heap ho
    rcases hc' with rfl | rfl <;> simp [l] at h1 <;> subst h1 <;> simp
  · have hc' := (markSetMt.mem_iff hM c).mpr hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    have h1 := mem_of_heap ho
    rcases hc' with rfl | rfl <;> simp [l] at h1 <;> subst h1 <;> decide

/-- `lean_mark_mt` has a return there, for any bytes. -/
theorem markMt_ok (rd : ByteReader) : ∃ rd', MarkMt 0x100 V rd
    (.ok ({ V with heap := V.heap.markRc [0x100, 0x200] markMtRc }, rd')) := by
  obtain ⟨rd', h⟩ := markWrites_exists V rd markMtRc (M := [0x100, 0x200]) (by decide)
  exact ⟨rd', [0x100, 0x200], markSetMt, h⟩

/-- After it, `R` and `C` are multi-threaded at `-1`, `S` is unchanged. -/
example : (V.heap.markRc [0x100, 0x200] markMtRc 0x100).map (·.1.rc) = some (-1) ∧
    (V.heap.markRc [0x100, 0x200] markMtRc 0x200).map (·.1.rc) = some (-1) ∧
    (V.heap.markRc [0x100, 0x200] markMtRc 0x300).map (·.1.rc) = some (-2) := by decide

/-- The facts apply: the global invariant is kept with nothing in flight,
so the counts are exact and `RCSoundMT` holds, and the marked counts are
multi-threaded counts of exactly their references. -/
example (rd : ByteReader) : ∃ V' rd', MarkMt 0x100 V rd (.ok (V', rd')) ∧
    GlobalInv V' (heldOf hl) [] [] ∧ RCSoundMT V'.heap (heldOf hl) := by
  obtain ⟨rd', h⟩ := markMt_ok rd
  have hG := before.markMt (fun M hM c hc _ o ho => ((pre.2.choose_spec.2) M hM c hc o ho).imp_right
    And.left) h
  exact ⟨_, rd', h, hG, hG.1.rcSoundMT_nil⟩

example (rd : ByteReader) : ∃ V' rd', MarkMt 0x100 V rd (.ok (V', rd')) ∧
    ∃ M S, MarkSet isUnshared V.heap 0x100 M ∧ Support V'.heap S ∧ ∀ c ∈ M, ∃ o' n,
      V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = some n ∧ o'.1.rc < 0 ∧
      (n : Int) = edgesFrom V'.heap S c + heldOf hl c := by
  obtain ⟨rd', h⟩ := markMt_ok rd
  exact ⟨_, rd', h, MarkMt.exact pre h⟩

/-- `lean_mark_persistent` from `R` marks all three: it walks through the
multi-threaded `S`. -/
theorem markSetPer : MarkSet hasRc V.heap 0x100 [0x100, 0x200, 0x300] where
  nodup := by decide
  sound := by
    intro c hc
    have hr : MarkReach hasRc V.heap 0x100 0x100 := .root rfl (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hr
    · exact .child hr rfl (by decide) rfl (by decide)
    · exact .child hr rfl (by decide) rfl (by decide)
  root := fun _ _ _ => by decide
  closed := by
    intro c hc o ho b hb _ _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have h1 := mem_of_heap ho
    rcases hc with rfl | rfl | rfl <;> simp [l] at h1 <;> subst h1 <;>
      simp [ObjBody.refs, ObjBody.fields, IsScalar] at hb ⊢
    omega

/-- After `lean_mark_persistent`, the global invariant still holds, and
no drop of a marked object writes anything, no deletion frees it and
nobody has the right to free it. -/
example (rd : ByteReader) : ∃ V' rd', MarkPersistent 0x100 V rd (.ok (V', rd')) ∧
    GlobalInv V' (heldOf hl) [] [] ∧ ∀ c ∈ [0x100, 0x200, 0x300],
      (∀ ext own, ¬ FreeRight V' ext own c) ∧
      (∀ V'' rd'', DecRef c V' rd' (.ok (V'', rd'')) → V'' = V' ∧ rd'' = rd') ∧
      (∀ a F H'', Deletion V'.heap a F H'' → c ∉ F) := by
  obtain ⟨rd', hw⟩ := markWrites_exists V rd (fun _ => 0) (M := [0x100, 0x200, 0x300]) (by decide)
  have h : MarkPersistent 0x100 V rd (.ok (_, rd')) := ⟨_, markSetPer, hw⟩
  obtain ⟨M, hM, hnf⟩ := MarkPersistent.never_freed h
  exact ⟨_, rd', h, before.markPersistent h, fun c hc => hnf c ((markSetPer.mem_iff hM c).mp hc)⟩

/-! ## The headroom bound -/

/-- `Headroom` on a finite heap, as a check. -/
def HeadroomCheck (l : List (Nat × Obj)) (L : List InFlight) : Prop :=
  ∀ p ∈ l, p.2.1.rc < 0 → Layout.rcStuckSt < p.2.1.rc →
    Layout.rcSticky - headroomIncs * Layout.rcIncMax ≤ p.2.1.rc - L.count (.incPending p.1) ∧
    (.skippedInc p.1 ∈ L → p.2.1.rc + L.count (.decPending p.1) ≤ Layout.rcStickyDrop)

instance (l : List (Nat × Obj)) (L : List InFlight) : Decidable (HeadroomCheck l L) := by
  unfold HeadroomCheck; exact inferInstance

theorem headroom_of_check {l : List (Nat × Obj)} {L : List InFlight} (h : HeadroomCheck l L) :
    Headroom (.ofList l) L :=
  fun a o ha => h (a, o) (mem_of_lookup ha)

/-- `S` with a drop and two increments in flight: the other thread
released its reference (the add of 1 pending), then acquired two, held
from their check, whose atomic add is pending. -/
example : GlobalCount (.ofList l) (heldOf [(0x100, 1), (0x300, 2)])
    ([.decPending 0x300] ++ List.replicate 2 (.incPending 0x300)) [] ∧
    Headroom (.ofList l) ([.decPending 0x300] ++ List.replicate 2 (.incPending 0x300)) :=
  ⟨globalCount_of_check (by decide), headroom_of_check (by decide)⟩

/-- The increments commit, as one atomic add of 2, with no headroom
hypothesis left to discharge (`GlobalCount.commitInc_headroom`), and the
bound still holds after (`Headroom.commitInc`). -/
example : Headroom ((LeanHeap.ofList l).setRc 0x300 (-2 - 2)) [.decPending 0x300] :=
  (headroom_of_check (l := l) (L := [.decPending 0x300] ++ List.replicate 2 (.incPending 0x300))
    (by decide)).commitInc (o := (⟨-2, 8, 0, 0⟩, .ctor [] [])) rfl (by decide)

/-- A frozen count (below `LEAN_RC_STICKY`) with a skipped increment and
a drop in flight: the bound holds, and the drop's commit leaves the count
where no drop frees it. -/
def lf : List (Nat × Obj) := [(0x300, (⟨Layout.rcSticky - 5, 8, 0, 0⟩, .ctor [] []))]

example : Headroom (.ofList lf) [.skippedInc 0x300, .decPending 0x300] ∧
    decRefCold (Layout.rcSticky - 5 + 1) = some (Layout.rcSticky - 5 + 1) := by
  have hH := headroom_of_check (l := lf) (L := [.skippedInc 0x300, .decPending 0x300]) (by decide)
  exact ⟨hH, (hH.commitDec_frozen (a := 0x300) (o := (⟨Layout.rcSticky - 5, 8, 0, 0⟩, .ctor [] [])) rfl
    (by decide) (by decide) (by simp) (by simp)).2.2⟩

/-- Lean's `frozen_shared_count_stays_shared` at its limit. -/
example : Layout.rcStuckSt < Layout.rcSticky - 4094 * Layout.rcIncMax :=
  frozen_shared_count_stays_shared (k := 4094) (by decide) (by simp)

/-- And one more maximal increment would reach the overflowed
single-threaded range. -/
example : ¬ Layout.rcStuckSt < Layout.rcSticky - 4095 * Layout.rcIncMax := by decide

end LeanObjectModelTests.Mark
