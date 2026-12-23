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

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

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

/-- The root is an object, every reference is to an object, and nothing
is being deleted: `MarkQuiet` holds of any marked list. -/
theorem quiet (M : List Nat) : MarkQuiet V.heap [] 0x100 M := by
  refine ⟨fun _ => ⟨rfl, by simp⟩, fun c _ => ⟨by simp, fun o ho b hb => ⟨?_, by simp⟩⟩⟩
  have key : ∀ p ∈ l, ∀ b ∈ p.2.2.refs, (l.lookup b).isSome := by decide
  exact key _ (mem_of_heap ho) b hb

/-- Some bytes encode the heap: the view is consistent. -/
theorem wf : ∃ rd, V.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l) (by decide) (by decide)
  exact ⟨rd, h, List.nodup_nil, by simp [V, AllocView.ofHeap], by simp [V, AllocView.ofHeap],
    by simp [V, AllocView.ofHeap], hW⟩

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

/-- The call is in `lean_mark_mt`'s domain. -/
theorem pre : MarkMtPre 0x100 V := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have hc' := (markSetMt.mem_iff hM c).mpr hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  have h1 := mem_of_heap ho
  rcases hc' with rfl | rfl <;> simp [l] at h1 <;> subst h1 <;> simp

/-- And `R` and `C` are in band: their counts are exact and negate above
the sticky band, so `MarkMt.exact` applies. -/
theorem inBand : MarkMtInBand (heldOf hl) 0x100 V := by
  have hS : Support V.heap [0x100, 0x200, 0x300] :=
    ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩
  refine ⟨_, hS, fun M hM c hc o ho => ?_⟩
  have hc' := (markSetMt.mem_iff hM c).mpr hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  have h1 := mem_of_heap ho
  rcases hc' with rfl | rfl <;> simp [l] at h1 <;> subst h1 <;> decide

/-- `lean_mark_mt` has a return there, for any bytes. -/
theorem markMt_ok (rd : ByteReader) : ∃ rd', MarkMt 0x100 V rd
    (.ok ({ V with heap := V.heap.markRc [0x100, 0x200] markMtRc }, rd')) := by
  obtain ⟨rd', h⟩ := markWrites_exists V rd markMtRc (M := [0x100, 0x200]) (by decide)
  exact ⟨rd', MarkMt.of_ok ⟨[0x100, 0x200], markSetMt, h⟩⟩

/-- After it, `R` and `C` are multi-threaded at `-1`, `S` is unchanged. -/
example : (V.heap.markRc [0x100, 0x200] markMtRc 0x100).map (·.1.rc) = some (-1) ∧
    (V.heap.markRc [0x100, 0x200] markMtRc 0x200).map (·.1.rc) = some (-1) ∧
    (V.heap.markRc [0x100, 0x200] markMtRc 0x300).map (·.1.rc) = some (-2) := by decide

/-- The facts apply: the global invariant is kept with nothing in flight,
so the counts are exact and `RCSoundMT` holds, and the marked counts are
multi-threaded counts of exactly their references. -/
example : ∃ rd V' rd', MarkMt 0x100 V rd (.ok (V', rd')) ∧
    GlobalInv V' (heldOf hl) [] [] ∧ V'.WF A rd' ∧ RCSoundMT V'.heap (heldOf hl) := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨rd', h⟩ := markMt_ok rd
  have hG := before.markMt_inBand hV (fun M _ => quiet M) (fun M hM c hc o ho =>
    ((inBand.choose_spec.2) M hM c hc o ho).imp_right And.left) h
  exact ⟨rd, _, rd', h, hG.1, hG.2.1, hG.1.1.rcSoundMT_nil⟩

/-- After it, every reference from a marked object is to a shared one:
`C` and `S` are both multi-threaded. -/
example : ∃ rd V' rd', MarkMt 0x100 V rd (.ok (V', rd')) ∧
    ∃ M, MarkSet isUnshared V.heap 0x100 M ∧ ∀ c ∈ M, ∀ o', V'.heap c = some o' →
      ∀ b ∈ o'.2.refs, b ∉ ([] : List Nat) ∧
        ∃ ob, V'.heap b = some ob ∧ isUnshared ob.1.rc = false := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨rd', h⟩ := markMt_ok rd
  exact ⟨rd, _, rd', h, (before.markMt_inBand hV (fun M _ => quiet M) (fun M hM c hc o ho =>
    ((inBand.choose_spec.2) M hM c hc o ho).imp_right And.left) h).2.2⟩

example (rd : ByteReader) : ∃ V' rd', MarkMt 0x100 V rd (.ok (V', rd')) ∧
    ∃ M S, MarkSet isUnshared V.heap 0x100 M ∧ Support V'.heap S ∧ ∀ c ∈ M, ∃ o' n,
      V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = some n ∧ o'.1.rc < 0 ∧
      (n : Int) = edgesFrom V'.heap S c + heldOf hl c := by
  obtain ⟨rd', h⟩ := markMt_ok rd
  exact ⟨_, rd', h, MarkMt.exact inBand h⟩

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
example : ∃ rd V' rd', MarkPersistent 0x100 V rd (.ok (V', rd')) ∧
    GlobalInv V' (heldOf hl) [] [] ∧ ∀ c ∈ [0x100, 0x200, 0x300],
      (∀ ext own, ¬ FreeRight V' ext own c) ∧
      (∀ V'' rd'', DecRef c V' rd' (.ok (V'', rd'')) → V'' = V' ∧ rd'' = rd') ∧
      (∀ a F H'', Deletion V'.heap a F H'' → c ∉ F) := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨rd', hw⟩ := markWrites_exists V rd (fun _ => 0) (M := [0x100, 0x200, 0x300]) (by decide)
  have h : MarkPersistent 0x100 V rd (.ok (_, rd')) := MarkPersistent.of_ok ⟨_, markSetPer, hw⟩
  obtain ⟨M, hM, hnf⟩ := MarkPersistent.never_freed h
  exact ⟨rd, _, rd', h, (before.markPersistent hV (fun M _ => ⟨quiet M, fun _ _ => by simp⟩) h).1,
    fun c hc => hnf c ((markSetPer.mem_iff hM c).mp hc)⟩

/-! ## The headroom bound -/

/-- `Headroom` on a finite heap, as a check. -/
def HeadroomCheck (l : List (Nat × Obj)) (L : List InFlight) (D : List Nat)
    (S : Nat → Nat := fun _ => 0) : Prop :=
  ∀ p ∈ l, p.1 ∉ D → p.2.1.rc < 0 → Layout.rcStuckSt < p.2.1.rc →
    Layout.rcSticky - headroomIncs * Layout.rcIncMax ≤
      p.2.1.rc - L.count (.incPending p.1) - (Layout.rcIncMax * S p.1 : Nat) ∧
    (p.2.1.rc ≤ Layout.rcSticky ∨ Undercounts L p.1 →
      p.2.1.rc + L.count (.decPending p.1) ≤ Layout.rcStickyDrop)

instance (l : List (Nat × Obj)) (L : List InFlight) (D : List Nat) (S : Nat → Nat) :
    Decidable (HeadroomCheck l L D S) := by
  unfold HeadroomCheck; exact inferInstance

theorem headroom_of_check {l : List (Nat × Obj)} {L : List InFlight} {D : List Nat} {S : Nat → Nat}
    (h : HeadroomCheck l L D S) : Headroom (.ofList l) L D S :=
  fun a o ha => h (a, o) (mem_of_lookup ha)

/-- `S` with a drop and two increments in flight: the other thread
released its reference (the add of 1 pending), then acquired two, held
from their check, whose atomic add is pending. -/
example : GlobalCount (.ofList l) (heldOf [(0x100, 1), (0x300, 2)])
    ([.decPending 0x300] ++ List.replicate 2 (.incPending 0x300)) [] ∧
    Headroom (.ofList l) ([.decPending 0x300] ++ List.replicate 2 (.incPending 0x300)) [] (fun _ => 0) :=
  ⟨globalCount_of_check (by decide), headroom_of_check (by decide)⟩

/-- The increments commit, as one atomic add of 2, with no headroom
hypothesis left to discharge (`GlobalCount.commitInc_headroom`), and the
bound still holds after (`Headroom.commitInc`). -/
example : Headroom ((LeanHeap.ofList l).setRc 0x300 (-2 - 2)) [.decPending 0x300] [] (fun _ => 0) := by
  have hc : HeadroomCheck l ([.decPending 0x300] ++ List.replicate 2 (.incPending 0x300)) [] := by
    decide
  have hH := headroom_of_check hc
  have h := hH.commitInc (k := 2) (a := 0x300) (L := [.decPending 0x300])
    (o := (⟨-2, 8, 0, 0⟩, .ctor [] [])) rfl (by decide) (fun h => by revert h; decide)
  exact h

/-- A frozen count (below `LEAN_RC_STICKY`) with a skipped increment and
a drop in flight: the bound holds, and the drop's commit leaves the count
where no drop frees it. -/
def lf : List (Nat × Obj) := [(0x300, (⟨Layout.rcSticky - 5, 8, 0, 0⟩, .ctor [] []))]

example : Headroom (.ofList lf) [.skippedInc 0x300, .decPending 0x300] [] (fun _ => 0) ∧
    decRefCold (Layout.rcSticky - 5 + 1) = some (Layout.rcSticky - 5 + 1) := by
  have hH := headroom_of_check (l := lf) (L := [.skippedInc 0x300, .decPending 0x300]) (D := []) (S := fun _ => 0)
    (by decide)
  exact ⟨hH, (hH.commitDec_frozen (a := 0x300) (o := (⟨Layout.rcSticky - 5, 8, 0, 0⟩, .ctor [] [])) rfl
    (by simp) (by decide) (by decide) (.inl (by decide)) (by simp)).2.2⟩

/-- Frozen before any check has seen it: an increment pending and a drop
pending at `LEAN_RC_STICKY`. The bound already covers the drop, and the
increment's check, which skips it, keeps the bound (`Headroom.skipInc`). -/
def lz : List (Nat × Obj) := [(0x300, (⟨Layout.rcSticky, 8, 0, 0⟩, .ctor [] []))]

example : Headroom (.ofList lz) [.skippedInc 0x300, .decPending 0x300] [] (fun _ => 0) :=
  (headroom_of_check (l := lz) (L := [.incPending 0x300, .decPending 0x300]) (D := []) (S := fun _ => 0)
    (by decide)).skipInc (o := (⟨Layout.rcSticky, 8, 0, 0⟩, .ctor [] [])) rfl (by decide)

/-- An object being deleted is not bound: its header is the worklist's
link, here a word that reads as a count too close to `LEAN_RC_STUCK_ST`,
which would break the bound on a live object. -/
def ld : List (Nat × Obj) := [(0x300, (⟨Layout.rcStuckSt + 1, 8, 0, 0⟩, .ctor [] []))]

example : Headroom (.ofList ld) [] [0x300] (fun _ => 0) ∧ ¬ Headroom (.ofList ld) [] [] (fun _ => 0) := by
  refine ⟨headroom_of_check (by decide), fun h => ?_⟩
  have := (h 0x300 _ rfl (by simp) (by decide) (by decide)).1
  revert this; decide

/-- The sign of a reset entry decides the sticky-drop guard: a count at
`LEAN_RC_STICKY_DROP` with one drop pending is bound only if it is
undercounted. A positive reset (the count ahead of its references) is
not an undercount, so the bound holds; a negative one is, and the drop
would take the count past `LEAN_RC_STICKY_DROP`. -/
def lsd : List (Nat × Obj) := [(0x300, (⟨Layout.rcStickyDrop, 8, 0, 0⟩, .ctor [] []))]

example : Headroom (.ofList lsd) [.reset 0x300 1, .decPending 0x300] [] (fun _ => 0) ∧
    ¬ Headroom (.ofList lsd) [.reset 0x300 (-1), .decPending 0x300] [] (fun _ => 0) := by
  refine ⟨headroom_of_check (by decide), fun h => ?_⟩
  have := (h 0x300 _ rfl (by simp) (by decide) (by decide)).2 (.inr (by decide))
  revert this; decide

/-- Lean's `frozen_shared_count_stays_shared` at its limit. -/
example : Layout.rcStuckSt < Layout.rcSticky - 4094 * Layout.rcIncMax :=
  frozen_shared_count_stays_shared (k := 4094) (by decide) (by simp)

/-- And one more maximal increment would reach the overflowed
single-threaded range. -/
example : ¬ Layout.rcStuckSt < Layout.rcSticky - 4095 * Layout.rcIncMax := by decide

/-! ## Graphs past the inline worklist

The failures and the abort clause on both sides: a graph whose walk
fills the inline worklist may fail at its growth (the `new[]` may fail),
leaving the counts written so far, and so may abort (the uncaught
projection); the small graph above may not. Both calls are in the
domain, on consistent views. -/

/-- An array of 17 references to one child: the walk pops the array and
pushes 17 words, the 17th into a full worklist. -/
def lw : List (Nat × Obj) :=
  [(0x100, (⟨1, 0, 0, Layout.tagArray⟩, .array 17 (List.replicate 17 0x400))),
    (0x400, (⟨17, 8, 0, 0⟩, .ctor [] []))]

def W : AllocView := .ofHeap (.ofList lw)

theorem wfW : ∃ rd, W.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lw) (by decide) (by decide)
  exact ⟨rd, h, List.nodup_nil, by simp [W, AllocView.ofHeap], by simp [W, AllocView.ofHeap],
    by simp [W, AllocView.ofHeap], hW⟩

theorem markSetW : MarkSet isUnshared W.heap 0x100
    (markClosure isUnshared W.heap 3 (markStart isUnshared W.heap 0x100)) :=
  markSet_of_check (by decide)

theorem preW : MarkMtPre 0x100 W := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := lw) ho
  simp only [lw, List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

/-- The walk makes one request, of 256 bytes (the worklist doubled to 32
slots of 8 bytes). -/
example : (markWalkExec isUnshared markMtRc 40 (.start W.heap 0x100)).map (·.reqs) =
    some [256] := by decide

/-- On `W`, in the domain, `lean_mark_mt` may abort, and may return, as
may `lean_mark_persistent`. -/
example : ∃ rd, W.WF A rd ∧ MarkMtPre 0x100 W ∧ MarkMt 0x100 W rd .abort ∧
    (∃ V' rd', MarkMt 0x100 W rd (.ok (V', rd'))) ∧ MarkPersistent 0x100 W rd .abort := by
  obtain ⟨rd, hV⟩ := wfW
  obtain ⟨rd', hw⟩ := markWrites_exists W rd markMtRc
    (M := markClosure isUnshared W.heap 3 (markStart isUnshared W.heap 0x100)) (by decide)
  exact ⟨rd, hV, preW, MarkMt.abort_of_exec hV.1 (fuel := 40) (by decide),
    ⟨_, rd', MarkMt.of_ok ⟨_, markSetW, hw⟩⟩, MarkPersistent.abort_of_exec hV.1 (fuel := 40) (by decide)⟩

/-- On `W`, a caught failure: the first growth request fails while the
array's 17th word is pushed, after its count was written; the child is
not reached. The view after has the array at `-1` and the child at 17. -/
example : ∃ rd V' rd', MarkMtResult 0x100 W rd (.failed 1 V' rd') ∧
    (V'.heap 0x100).map (·.1.rc) = some (-1) ∧ (V'.heap 0x400).map (·.1.rc) = some 17 := by
  obtain ⟨rd, hV⟩ := wfW
  have ht : MarkFails isUnshared markMtRc W.heap 0x100 1
      ((markFailExec isUnshared markMtRc 1 40 (.start W.heap 0x100)).get (by decide)) :=
    markFails_of_exec (fuel := 40) Nat.one_pos (Option.some_get _).symm
  obtain ⟨rd', hr⟩ := MarkResults.failed_exists (fun _ h => isUnshared_markMtRc h) hV.1 ht
  exact ⟨rd, _, rd', hr, by decide, by decide⟩

/-- And that is the only failure at the first request: every result
failed there has the array at `-1` and the child at 17 (the failure is
in the one iteration that makes the request, `MarkFails.unique`), the
array's count bytes are those of `-1`, and the child's count bytes are
untouched. -/
example (rd : ByteReader) (V' : AllocView) (rd' : ByteReader)
    (h : MarkMtResult 0x100 W rd (.failed 1 V' rd')) :
    (V'.heap 0x100).map (·.1.rc) = some (-1) ∧ (V'.heap 0x400).map (·.1.rc) = some 17 ∧
    BytesAt rd' 0x100 (rcBytes (-1)) ∧ ∀ x, 0x400 ≤ x → x < 0x404 → rd' x = rd x := by
  obtain ⟨t, ht, hw⟩ := h
  have ht0 : MarkFails isUnshared markMtRc W.heap 0x100 1
      ((markFailExec isUnshared markMtRc 1 40 (.start W.heap 0x100)).get (by decide)) :=
    markFails_of_exec (fuel := 40) Nat.one_pos (Option.some_get _).symm
  rw [ht.unique ht0] at hw
  have hd : ((markFailExec isUnshared markMtRc 1 40 (.start W.heap 0x100)).get
      (by decide)).done = [0x100] := by decide
  rw [hd] at hw
  obtain ⟨hV, hfr, hby⟩ := hw
  obtain ⟨o, ho⟩ : ∃ o, W.heap 0x100 = some o ∧ markMtRc o.1.rc = -1 :=
    ⟨_, (Option.some_get (by decide : (W.heap 0x100).isSome)).symm, by decide⟩
  rw [hV]
  refine ⟨by decide, by decide, ?_, fun x h1 h2 => hfr x (by simp; omega)⟩
  have := hby 0x100 (by simp) o ho.1
  rwa [ho.2] at this

/-- On `V`, in the domain, whose walk never fills the inline worklist,
neither helper may fail, so neither may abort. -/
example : ∃ rd, V.WF A rd ∧ MarkMtPre 0x100 V ∧ ¬ MarkMt 0x100 V rd .abort ∧
    ¬ MarkPersistent 0x100 V rd .abort := by
  obtain ⟨rd, hV⟩ := wf
  exact ⟨rd, hV, pre, MarkMt.not_abort_of_exec hV.1 (fuel := 10) (by decide),
    MarkPersistent.not_abort_of_exec hV.1 (fuel := 10) (by decide)⟩

/-- The traversal's end on `W`: it terminates, at the `MarkSet`'s heap. -/
example : ∃ rd, W.WF A rd ∧ ∃ t, MarkRun isUnshared markMtRc (.start W.heap 0x100) t ∧
    t.todo = [] ∧ t.heap = W.heap.markRc
      (markClosure isUnshared W.heap 3 (markStart isUnshared W.heap 0x100)) markMtRc := by
  obtain ⟨rd, hV⟩ := wfW
  have he := markRun_end (fun _ h => isUnshared_markMtRc h) hV.1 (w := 0x100) (.inr rfl)
  obtain ⟨t, hr, ht⟩ := he.1
  exact ⟨rd, hV, t, hr, ht, (he.2 t hr ht _ markSetW).1⟩

/-! ## The resets

`lean_mark_mt` of a lone object whose count it resets to
`LEAN_RC_STICKY` (read as `0x70000000`), held `n` times by the threads:
the global invariant holds before, and after with the resets'
corrections, and the headroom bound too; without the corrections the
global count breaks. Three resets: a single-threaded count at
`-LEAN_RC_STICKY_DROP` (frozen ahead of its references), an overflowed
one (untracked before), and `INT_MAX` (frozen behind its references). -/

def lr (rc : Int) : List (Nat × Obj) := [(0x100, (⟨rc, 8, 0, 0⟩, .ctor [] []))]

def Vr (rc : Int) : AllocView := .ofHeap (.ofList (lr rc))

theorem quietR (rc : Int) (M : List Nat) : MarkQuiet (Vr rc).heap [] 0x100 M := by
  refine ⟨fun _ => ⟨rfl, by simp⟩, fun c _ => ⟨by simp, fun o ho b hb => ?_⟩⟩
  have h1 := mem_of_lookup (l := lr rc) ho
  simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  simp [ObjBody.refs, ObjBody.fields] at hb

theorem supportR (rc : Int) : Support (Vr rc).heap [0x100] :=
  ⟨by decide, fun a ha => lookup_isSome_mem (l := lr rc) ha⟩

theorem markSetR {rc : Int} (hu : isUnshared rc = true) :
    MarkSet isUnshared (Vr rc).heap 0x100 [0x100] where
  nodup := by decide
  sound := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact .root rfl hu
  root := fun _ _ _ => by simp
  closed := fun c hc o ho b hb => by
    have h1 := mem_of_lookup (l := lr rc) ho
    simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    simp [ObjBody.refs, ObjBody.fields] at hb

/-- A reset, in the domain, from a consistent view: the facts' conclusions
with the corrections `markResetLedger` gives, and the break without
them. -/
theorem resetCase {rc : Int} {hl : List (Nat × Nat)} (hu : isUnshared rc = true)
    (hr : markMtResets rc = true) (hok : HeapListOK A (lr rc)) (hG : Check (lr rc) hl [] [])
    (hH : HeadroomCheck (lr rc) [] [])
    (hgap : ((0x70000000 : Int) = edgesFrom (Vr rc).heap [0x100] 0x100 + heldOf hl 0x100) → False) :
    ∃ rd V' rd', (Vr rc).WF A rd ∧ MarkMtPre 0x100 (Vr rc) ∧ MarkMt 0x100 (Vr rc) rd (.ok (V', rd')) ∧
      GlobalInv V' (heldOf hl) (markResetLedger (Vr rc).heap [0x100] (heldOf hl) [] [0x100]) [] ∧
      Headroom V'.heap (markResetLedger (Vr rc).heap [0x100] (heldOf hl) [] [0x100]) [] (fun _ => 0) ∧
      ¬ GlobalCount V'.heap (heldOf hl) [] [] := by
  obtain ⟨rd, hE, hW⟩ := HeapListOK.encodes_within (l := lr rc) (by simp [lr]) hok
  have hV : (Vr rc).WF A rd := ⟨hE, List.nodup_nil, by simp [Vr, AllocView.ofHeap],
    by simp [Vr, AllocView.ofHeap], by simp [Vr, AllocView.ofHeap], hW⟩
  have hM := markSetR hu
  obtain ⟨rd', hw⟩ := markWrites_exists (Vr rc) rd markMtRc (M := [0x100]) (by decide)
  have hm : MarkMt 0x100 (Vr rc) rd (.ok (_, rd')) := MarkMt.of_ok ⟨_, hM, hw⟩
  have before : GlobalInv (Vr rc) (heldOf hl) [] [] := ⟨globalCount_of_check hG, fun _ h => by cases h⟩
  obtain ⟨M, hM', hG', -, -⟩ := before.markMt hV (fun M _ => quietR rc M) (supportR rc) hm
  have hMM : M = [0x100] := by
    have := hM'.perm hM
    exact List.perm_singleton.mp this
  subst hMM
  refine ⟨rd, _, rd', hV, ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩, hm, hG',
    (headroom_of_check hH).markMt hM (fun c _ _ o ho => by
      have h1 := mem_of_lookup (l := lr rc) ho
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      simp only [hr, ite_true, List.count_nil]
      decide) _ _, fun hbad => ?_⟩
  · have h1 := mem_of_lookup (l := lr rc) ho
    simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1; simp
  · have := ((globalCount_of_check hG).markMt_iff (supportR rc) hM (fun _ _ => by simp)).mp hbad
      0x100 (by simp) _ rfl hr
    simp only [ledgerAt_nil, Int.add_zero] at this
    exact hgap this

/-- The corrections of a reset at `0x60000000` (`-LEAN_RC_STICKY_DROP`),
held `0x60000000` times: the frozen count is `0x10000000` ahead. -/
example : markResetLedger (Vr 0x60000000).heap [0x100] (heldOf [(0x100, 0x60000000)]) [] [0x100] =
    [.reset 0x100 0x10000000] :=
  markResetLedger_single rfl (by decide) (by decide) (by decide)

example := resetCase (rc := 0x60000000) (hl := [(0x100, 0x60000000)]) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide)

/-- An overflowed single-threaded count, not read before: after the reset
it is read, `0x70000000 - 3` ahead of its three references. -/
example : markResetLedger (Vr Layout.rcStuckSt).heap [0x100] (heldOf [(0x100, 3)]) [] [0x100] =
    [.reset 0x100 (0x70000000 - 3)] :=
  markResetLedger_single rfl (by decide) (by decide) (by decide)

example := resetCase (rc := Layout.rcStuckSt) (hl := [(0x100, 3)]) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide)

/-- `INT_MAX` references: the frozen count is `0x0fffffff` behind them,
a negative correction, which undercounts. -/
example : markResetLedger (Vr Layout.intMax).heap [0x100] (heldOf [(0x100, 0x7fffffff)]) [] [0x100] =
    [.reset 0x100 (-0x0fffffff)] ∧ Undercounts [.reset 0x100 (-0x0fffffff)] 0x100 :=
  ⟨markResetLedger_single rfl (by decide) (by decide) (by decide), by decide⟩

example := resetCase (rc := Layout.intMax) (hl := [(0x100, 0x7fffffff)]) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide)

/-! ## The headroom bound after each write (`Headroom.markMt`)

A reset tolerates pending increments and drops within their margins and
an existing `skippedInc`: the frozen count binds the drops already. A
count negated in band with an inherited undercount breaks the bound. -/

/-- A count reset with an increment, a drop and a skipped increment on
the ledger: the bound holds after. -/
def Lp : List InFlight := [.incPending 0x100, .decPending 0x100, .skippedInc 0x100]

example : Headroom ((Vr 0x60000000).heap.markRc [0x100] markMtRc)
    (Lp ++ markResetLedger (Vr 0x60000000).heap [0x100] (heldOf []) Lp [0x100]) [] (fun _ => 0) :=
  Headroom.markMt (L := Lp) (headroom_of_check (l := lr 0x60000000) (S := fun _ => 0) (by decide))
    (markSetR (by decide))
    (fun c hc _ o ho => by
      have h1 := mem_of_lookup (l := lr 0x60000000) ho
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      decide) _ _

/-- The reset's margins are inclusive: exactly `headroomIncs *
LEAN_RC_INC_MAX` increments and `0x10000000` drops pending on a count
reset to `LEAN_RC_STICKY` keep the bound (the drops land exactly at
`LEAN_RC_STICKY_DROP`). -/
def Lb : List InFlight :=
  List.replicate (headroomIncs * Layout.rcIncMax) (.incPending 0x100) ++
    List.replicate 0x10000000 (.decPending 0x100)

example : Headroom ((Vr 0x60000000).heap.markRc [0x100] markMtRc)
    (Lb ++ markResetLedger (Vr 0x60000000).heap [0x100] (heldOf []) Lb [0x100]) [] (fun _ => 0) :=
  Headroom.markMt (L := Lb)
    (fun a o ho _ hneg => by
      have h1 := mem_of_lookup (l := lr 0x60000000) ho
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact absurd hneg (by decide))
    (markSetR (by decide))
    (fun c hc _ o ho => by
      have h1 := mem_of_lookup (l := lr 0x60000000) ho
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have hr : markMtResets 0x60000000 = true := by decide
      simp only [hr, ite_true, Lb, List.count_append, List.count_replicate_self,
        List.count_replicate]
      refine ⟨by simp, ?_⟩
      simp [Layout.rcSticky, Layout.rcStickyDrop, Layout.intMin]) _ _

/-! ## The headroom bound reads no attributed increment

`Headroom`'s underflow clause charges only `incPending` entries (its
no-thaw clause reads the pending drops and `Undercounts`): an edge
writer's outstanding slots (`edgeInc` entries) are references written
before their increment, which the writer makes in one step
(`PendStep.resolve`, `IncRefN` with its checks), and the bound reserves
no room for them (`Headroom.edgeInc_irrel`). The bound as it stood, which
also subtracted `edgeIncTo`, is strictly stronger: a synthetic ledger
of `headroomIncs * LEAN_RC_INC_MAX` outstanding edges to a count at
`LEAN_RC_STICKY - 2` meets `Headroom` and fails the old bound. (A
`lean_mk_array` fill of that many slots owes one increment fewer, its
first slot taking the owned argument's reference, which still separates
the two; the heap here holds the target alone.) -/

/-- The bound with attributed increments charged, as `Headroom` stated it
before. -/
def HeadroomWithEdges (H : LeanHeap) (L : List InFlight) (D : List Nat) : Prop :=
  ∀ a o, H a = some o → a ∉ D → o.1.rc < 0 → Layout.rcStuckSt < o.1.rc →
    Layout.rcSticky - headroomIncs * Layout.rcIncMax ≤
      o.1.rc - L.count (.incPending a) - edgeIncTo L a ∧
    (o.1.rc ≤ Layout.rcSticky ∨ Undercounts L a →
      o.1.rc + L.count (.decPending a) ≤ Layout.rcStickyDrop)

/-- The old bound implies the new one. -/
theorem HeadroomWithEdges.headroom {H : LeanHeap} {L : List InFlight} {D : List Nat}
    (h : HeadroomWithEdges H L D) : Headroom H L D (fun _ => 0) := fun a o ho haD h0 h1 => by
  obtain ⟨k1, k2⟩ := h a o ho haD h0 h1
  exact ⟨by simp only [Nat.mul_zero]; omega, k2⟩

/-- The edge writer's outstanding slots: `headroomIncs * LEAN_RC_INC_MAX`
edges from `0x200` to `0x100`, each awaiting its increment. -/
def Le : List InFlight := List.replicate (headroomIncs * Layout.rcIncMax) (.edgeInc 0x200 0x100)

theorem edgeIncTo_Le : edgeIncTo Le 0x100 = headroomIncs * Layout.rcIncMax := by
  simp [Le, edgeIncTo]

theorem count_Le (x : InFlight) (hx : ∀ r b, x ≠ .edgeInc r b) : Le.count x = 0 :=
  List.count_eq_zero_of_not_mem fun hm => hx 0x200 0x100 (List.eq_of_mem_replicate hm)

/-- The new bound admits the fill. -/
theorem headroom_Le : Headroom (Vr (Layout.rcSticky - 2)).heap Le [] (fun _ => 0) :=
  (Headroom.edgeInc_irrel (L := []) fun x hx => (count_Le x hx).symm).mp
    (headroom_of_check (l := lr (Layout.rcSticky - 2)) (S := fun _ => 0) (by decide))

/-- The old bound rejects it. -/
theorem not_headroomWithEdges_Le : ¬ HeadroomWithEdges (Vr (Layout.rcSticky - 2)).heap Le [] :=
  fun h => by
    have := (h 0x100 _ rfl (by simp) (by decide) (by decide)).1
    rw [edgeIncTo_Le, count_Le _ (fun _ _ => by simp)] at this
    exact absurd this (by decide)

/-- So the weakening is strict. -/
example : ∃ H L D, Headroom H L D (fun _ => 0) ∧ ¬ HeadroomWithEdges H L D :=
  ⟨_, _, _, headroom_Le, not_headroomWithEdges_Le⟩

/-- A count `1` negated to `-1` with a skipped increment on the ledger:
the hypothesis fails, and so does the bound. -/
example : ¬ Headroom ((Vr 1).heap.markRc [0x100] markMtRc) [.skippedInc 0x100] [] (fun _ => 0) := fun h => by
  have := (h 0x100 _ (LeanHeap.markRc_of_mem (List.mem_singleton_self _) rfl) (by simp)
    (by decide) (by decide)).2 (.inr (by decide))
  revert this; decide

end LeanObjectModelTests.Mark
