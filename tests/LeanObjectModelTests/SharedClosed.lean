/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkSplit

/-!
# The shared closure's exclusions

`GState.SharedClosed` (the `Discipline` field `sharedClosed`) asks of a
shared object off the deletion list and no marking's that each owning
edge, its `stale` entries excluded, is to a shared object. Each of its
three exclusions is needed for the invariant over bare states: at each
state below `SharedClosed` holds and the form without that exclusion
fails. The first two are reached by the model's steps; the third is not
a case the discipline admits (a shared object off the deletion list and
unmarked is `Visible`, so `Discipline.staleSource` leaves it no `stale`
entry), only one a bare `GState` can be.

- (i) a marked source (`pause_closed`): `MarkSplit.lean`'s pause, by the
  split marking's own steps (`MarkSplit.start`, `MarkSplit.step`), the
  parent `R` written shared and marked, its unshared child `C` still on
  the worklist;
- (ii) a source on the deletion list (`spendDel_closed`): the caught
  failure of `MarkSplit.lean` on an allocator-backed array, by the split
  steps (`MarkSplit.start`, `MarkSplit.fail`) and the cleanup's spend of
  the thread's one reference (`MarkCleanup.spendDel`, a deletion's
  start, `DelStep.start`): the array, marked shared with its unshared
  child, enters the deletion list and its mark goes (`Marking.unmark`);
- (iii) `stale` edges (`stale_closed`): a shared object off the deletion
  list, unmarked, with a `stale` entry to an address holding an
  unshared object at count 1 (the edge's old target freed and the
  address adopted again), built directly, not reached by steps, and not
  a state of the discipline: there the exclusion is implied by
  `staleSource` (and the split marking marks no source with a `stale`
  entry, `MarkSplit.step`, `MarkSplit.fail`), so it is harmless but not
  necessary for `Discipline.sharedClosed`.

And the closure is a real constraint: a chain `R → S → T` with `S` alone
shared is not `SharedClosed` (`chain_not_closed`), the case a walk from
`R` (marking `R`, skipping `S`) leaves `T` unshared, at a state the
global accounting (`GlobalInv`: the call holding `R` alone, `S` and `T`
each counted by their one incoming edge) admits.
-/

namespace LeanObjectModelTests.SharedClosed

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark
open LeanObjectModelTests.MarkSplit

private abbrev A : AddrProfile := .aarch64_va48

/-- No object of the call. -/
private abbrev Q : Nat → Prop := fun _ => False

/-! ## The forms without each exclusion -/

/-- `GState.SharedClosed` without exclusion (i): a marked source too. -/
def ClosedMarkedToo (g : GState) : Prop :=
  ∀ y oy x, g.V.heap y = some oy → isUnshared oy.1.rc = false → y ∉ g.D →
    g.L.count (.stale y x) < oy.2.refs.count x →
    ∃ ox, g.V.heap x = some ox ∧ isUnshared ox.1.rc = false

/-- `GState.SharedClosed` without exclusion (ii): a source on the deletion
list too. -/
def ClosedDeletingToo (g : GState) : Prop :=
  ∀ y oy x, g.V.heap y = some oy → isUnshared oy.1.rc = false → ¬ g.Marked y →
    g.L.count (.stale y x) < oy.2.refs.count x →
    ∃ ox, g.V.heap x = some ox ∧ isUnshared ox.1.rc = false

/-- `GState.SharedClosed` without exclusion (iii): a `stale` edge too. -/
def ClosedStaleToo (g : GState) : Prop :=
  ∀ y oy x, g.V.heap y = some oy → isUnshared oy.1.rc = false → y ∉ g.D → ¬ g.Marked y →
    0 < oy.2.refs.count x →
    ∃ ox, g.V.heap x = some ox ∧ isUnshared ox.1.rc = false

/-- An object of a list heap with some counts rewritten is one of the
list's, its count rewritten when at an address of `M`. -/
theorem heap_cases {l : List (Nat × Obj)} {M : List Nat} {f : Int → Int} {y : Nat} {oy : Obj}
    (h : (LeanHeap.ofList l).markRc M f y = some oy) :
    ∃ o, (y, o) ∈ l ∧ (y ∈ M → oy = ({ o.1 with rc := f o.1.rc }, o.2)) ∧ (y ∉ M → oy = o) := by
  unfold LeanHeap.markRc at h
  by_cases hy : y ∈ M
  · simp only [hy, ↓reduceIte] at h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨o, mem_of_lookup_eq_some ho, fun _ => rfl, fun h' => absurd hy h'⟩
  · simp only [hy, ↓reduceIte] at h
    exact ⟨oy, mem_of_lookup_eq_some h, fun h' => absurd h' hy, fun _ => rfl⟩

/-- A negation's test is false when the proposition holds, whatever its
instance (the cleanup's filter decides classically). -/
theorem decide_not_of {p : Prop} {inst : Decidable p} (h : p) :
    @decide (¬ p) (@instDecidableNot p inst) = false := by
  simp [h]

/-! ## (i) A walk in progress -/

/-- `R` is marked at the pause. -/
theorem pause_marked (rd' : ByteReader) : (sp2 rd').Marked 0x100 := by
  have hd : rp1.done = [0x100] := by decide
  exact ⟨rp1, List.mem_singleton_self _, by rw [hd]; simp⟩

/-- **A walk in progress** (exclusion (i)): after the split marking's
start and the iteration that marks the parent `R` (`0x100`), `R`'s count
is written shared and `R` is marked, its unshared child `C` (`0x200`)
still on the worklist. The state is `SharedClosed` (the only shared
unmarked object, `S` at `0x300`, has no reference), and the form that
does not exclude a marked source fails at `R`'s edge to `C`. -/
theorem pause_closed : ∃ rd rd', MarkSplit A Q (sp0 rd) (sp1 rd) ∧ MarkSplit A Q (sp1 rd) (sp2 rd') ∧
    0x200 ∈ rp1.todo ∧ (sp2 rd').SharedClosed ∧ ¬ ClosedMarkedToo (sp2 rd') := by
  obtain ⟨rd, rd', h01, h12, -, -, -, -, -, htodo, -⟩ := pause
  refine ⟨rd, rd', h01, h12, htodo, ?_, fun h => ?_⟩
  · intro y oy x hy hu _ hym hlt
    obtain ⟨o, hmem, h1, h2⟩ := heap_cases (l := l) hy
    simp only [l, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (pause_marked rd') hym
    · rw [h2 (by decide)] at hu; exact absurd hu (by decide)
    · rw [h2 (by decide)] at hlt; simp [ObjBody.refs, ObjBody.fields] at hlt
  · have hR : (sp2 rd').V.heap 0x100 = some (⟨-1, 24, 2, 0⟩, op.2) := by
      show Vp1.heap 0x100 = _; decide
    obtain ⟨ox, hx, hs⟩ := h 0x100 _ 0x200 hR (by decide) (by simp [sp2])
      (by rw [L2_nil]; decide)
    have hC : (sp2 rd').V.heap 0x200 = some (⟨1, 8, 0, 0⟩, .ctor [] []) := by
      show Vp1.heap 0x200 = _; decide
    rw [hC] at hx; cases hx; exact absurd hs (by decide)

/-! ## (ii) A failed record's marked object, deleted -/

/-- `MarkSplit.lean`'s heap of the caught failure (the array `0x100` of
17 references to the leaf `0x400`), the array allocator-backed, so that
its deletion can start. -/
def Wb : AllocView := ⟨.ofList lw, [], [(0x100, ow.extent)]⟩

theorem wfWb : ∃ rd, Wb.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lw) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [Wb], by decide, fun b hb => ?_, hW⟩
  simp only [Wb, List.mem_singleton] at hb
  subst hb
  refine ⟨⟨ow, rfl, by decide⟩, fun c oc hc hne => ?_, fun q hq => by simp [Wb] at hq, by decide⟩
  have hm := mem_of_lookup_eq_some hc
  simp only [lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hne
  · decide

def sb0 (rd : ByteReader) : GState := ⟨Wb, rd, hw, [], [], [], [], [], [], []⟩

def sb1 (rd : ByteReader) : GState := { sb0 rd with marks := [rw0] }

def Wb1 : AllocView := { Wb with heap := Wb.heap.markRc [0x100] markMtRc }

def sb2 (rd' : ByteReader) : GState :=
  ⟨Wb1, rd', hw, [] ++ markResetLedger Wb.heap [0x100, 0x400] hw [] [0x100], [], [], [], [], [rw1], []⟩

/-- The failed record once the cleanup spent its reference and the
deletion took the array: unmarked at the deletion list, its reservation
what the deletion does not reach, nothing. -/
def rd1 : Marking := { (rw1.spend 0x100).unmark [0x100] with res := [] }

/-- The state after the cleanup's spend of the reference: the deletion
of the array started (its count word written `0`), the array on the
deletion list. -/
def sd (rd'' : ByteReader) : GState :=
  ⟨Wb1, rd'', fun q => hw q - single 0x100 q,
    [] ++ markResetLedger Wb.heap [0x100, 0x400] hw [] [0x100], [0x100], [⟨some (0x100, 0), []⟩],
    [], [], [rd1], []⟩

theorem sb2_L (rd' : ByteReader) : (sb2 rd').L = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  obtain ⟨c, hc, hr, -, -⟩ := markResetLedger_mem (List.mem_append.mp hx |>.resolve_left (by simp))
  simp only [List.mem_singleton] at hc
  subst hc
  exact absurd hr (by decide)

theorem Wb1_arr : Wb1.heap 0x100 = some ({ ow.1 with rc := markMtRc ow.1.rc }, ow.2) := by decide

/-- **A failed record's marked object, deleted** (exclusion (ii)): the
split marking's start and the iteration whose growth request fails
(`MarkSplit.fail`) leave the array `0x100` marked, its count written
shared (`-1`), its child `0x400` unshared (count 17) and reserved; the
cleanup's spend of the thread's one parked reference
(`MarkCleanup.spendDel`) starts the array's deletion: the array enters
the deletion list, its mark goes, and the deletion reaches the child, so
the record reserves nothing. Both states are `SharedClosed` (the array
marked, then on the deletion list; the child unshared), and at the
second the form that does not exclude a source on the deletion list
fails at the array's edge to the child. -/
theorem spendDel_closed : ∃ rd rd' rd'',
    MarkSplit A Q (sb0 rd) (sb1 rd) ∧ MarkSplit A Q (sb1 rd) (sb2 rd') ∧
    MarkCleanup A (single 0x100) (sb2 rd') (sd rd'') ∧
    (sb2 rd').Marked 0x100 ∧ (sb2 rd').SharedClosed ∧
    0x100 ∈ (sd rd'').D ∧ ¬ (sd rd'').Marked 0x100 ∧ (sd rd'').SharedClosed ∧
    ¬ ClosedDeletingToo (sd rd'') := by
  obtain ⟨rd, hV⟩ := wfWb
  obtain ⟨rd', hwr⟩ := markWrites_exists Wb rd markMtRc (M := [0x100]) (by decide)
  have hS : Support Wb.heap [0x100, 0x400] := ⟨by decide, fun a ha => lookup_isSome_mem (l := lw) ha⟩
  have hpriv : ∀ x, ¬ (sb1 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.allParked, sb1, sb0, rw0] at h
    · have h1 := mem_of_lookup (l := lw) ho
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide)
  have h01 : MarkSplit A Q (sb0 rd) (sb1 rd) :=
    .start (parked := hw) ow_at (by decide) (show 0 < hw 0x100 by decide) markSetW preW
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt ow_at) rfl
  have hst : MarkStep isUnshared markMtRc (rw0.walk (sb1 rd).V.heap) tw1 :=
    .mark (x := 0x100) (rest := []) (o := ow) rfl (by decide) ow_at (by decide)
  have h12 : MarkSplit A Q (sb1 rd) (sb2 rd') :=
    .fail (i := 0) (k := 1) rfl rfl rfl hst ⟨by decide, by decide⟩ (fun _ => ⟨List.not_mem_nil, hV.countWordAt ow_at⟩)
      (fun y hy => by
        have : tw1.done.drop rw0.done.length = [0x100] := by decide
        rw [this, List.mem_singleton] at hy
        subst hy
        exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      hS hwr rfl rfl rfl rfl rfl rfl rfl rfl
  -- the deletion's start, of the array's one reference
  have hV₁ : Wb1.WF A rd' := hV.markWrites
    (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; simp [LeanHeap.Live]; rfl)
    (fun c hc o ho => by
      simp only [List.mem_singleton] at hc; subst hc
      rw [show Wb.heap 0x100 = some ow from rfl] at ho; cases ho
      simp only [RcRange, Layout.intMin, Layout.intMax]; decide) hwr
  have hdel : DelStep A (single 0x100) (sb2 rd') (sd (writeBytes rd' 0x100 (rcBytes 0))) :=
    .start Wb1_arr (by simp [sb2]) (fun _ _ => ⟨by simp [ow], by simp [ow]⟩) (by decide) (show hw 0x100 = 1 by decide)
      (fun x hx => by rw [sb2_L] at hx; cases hx) (fun x => by rw [sb2_L]; rfl)
      (hV₁.countWordAt Wb1_arr) (by unfold AllocBacked; exact List.mem_singleton_self _) rfl
      (fun x hx => writeBytes_writesOnly _ 0x100 (rcBytes 0) x (by simpa [rcBytes] using hx))
      (fun _ => writeBytes_bytesAt _ _ _) (fun h => absurd h (by decide)) rfl rfl rfl rfl
  have hreach : ∀ x ∈ rw1.res, (sd (writeBytes rd' 0x100 (rcBytes 0))).DelReach x := by
    intro x hx
    have e : rw1.res = [0x100, 0x400] := Mw_eq
    rw [e] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hroot : (sd (writeBytes rd' 0x100 (rcBytes 0))).DelReach 0x100 :=
      .root (List.mem_singleton_self _)
    rcases hx with rfl | rfl
    · exact hroot
    · refine .edge hroot Wb1_arr ?_ trivial
      show (sb2 rd').L.count _ < _
      rw [sb2_L]; decide
  have hcl : MarkCleanup A (single 0x100) (sb2 rd') (sd (writeBytes rd' 0x100 (rcBytes 0))) := by
    refine .spendDel (i := 0) (r := rw1) rfl rfl (by decide) hdel rfl rfl
      (fun r' hr' hf => by simp only [sb2, List.mem_singleton] at hr'; subst hr'; cases hf) ?_ rfl
    simp only [sd, sb2, List.set_cons_zero, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [List.filter_eq_nil_iff.mpr ?_]
    · rfl
    · intro x hx
      exact fun h => absurd ((decide_not_of (hreach x hx)).symm.trans h) Bool.false_ne_true
  have hd : rw1.done = [0x100] := by decide
  have hmk : (sb2 rd').Marked 0x100 := ⟨rw1, List.mem_singleton_self _, by rw [hd]; simp⟩
  have hunm : ¬ (sd (writeBytes rd' 0x100 (rcBytes 0))).Marked 0x100 := by
    rintro ⟨r, hr, hx⟩
    simp only [sd, List.mem_singleton] at hr
    subst hr
    simp [rd1, Marking.unmark] at hx
  refine ⟨rd, rd', _, h01, h12, hcl, hmk, ?_, List.mem_singleton_self _, hunm, ?_, fun h => ?_⟩
  · intro y oy x hy hu _ hym hlt
    obtain ⟨o, hmem, h1, h2⟩ := heap_cases (l := lw) hy
    simp only [lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hmk hym
    · rw [h2 (by decide)] at hu; exact absurd hu (by decide)
  · intro y oy x hy hu hyD _ hlt
    obtain ⟨o, hmem, h1, h2⟩ := heap_cases (l := lw) hy
    simp only [lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hyD
    · rw [h2 (by decide)] at hu; exact absurd hu (by decide)
  · obtain ⟨ox, hx, hs⟩ := h 0x100 _ 0x400 Wb1_arr (by decide) hunm
      (by show (sb2 rd').L.count _ < _; rw [sb2_L]; decide)
    have hC : Wb1.heap 0x400 = some (⟨17, 8, 0, 0⟩, .ctor [] []) := by decide
    rw [show (sd (writeBytes rd' 0x100 (rcBytes 0))).V.heap = Wb1.heap from rfl, hC] at hx
    cases hx; exact absurd hs (by decide)

/-! ## (iii) A stale edge to an address adopted again -/

/-- A shared constructor `Y` (`0x100`, count `-1`) whose one slot names
`0x200`, and at `0x200` an unshared leaf at count 1. -/
def lx : List (Nat × Obj) :=
  [(0x100, (⟨-1, 16, 1, 0⟩, .ctor [0x200] [])), (0x200, (⟨1, 8, 0, 0⟩, .ctor [] []))]

/-- `Y`'s slot a `stale` entry: its edge given up, and the address it
names freed and adopted again by an unshared object. -/
def gx (rd : ByteReader) : GState :=
  ⟨.ofHeap (.ofList lx), rd, heldOf [(0x100, 1), (0x200, 1)], [.stale 0x100 0x200], [], [], [], [], [],
    []⟩

/-- **A stale edge** (exclusion (iii)): `Y` shared, off the deletion list
and unmarked, its one edge to `0x200` a `stale` entry, `0x200` an
unshared object at count 1. The state is `SharedClosed` (the edge is
discounted), and the form that counts `stale` entries fails at it. This
state is built directly: the route to it (the slot given up while `Y`
was unshared, `SlotAct.giveUp`; the old target freed; `Y` marked shared
by a walk that meets the freed address; the address adopted again,
`AllocStep.adopt`) is not run here. It shows the exclusion needed for
the invariant over bare states only: no state of the discipline has it,
`Y` being shared, off the deletion list and unmarked, so `Visible`, and
`Discipline.staleSource` asking a `stale` entry's source to be deleting
or not visible. -/
theorem stale_closed (rd : ByteReader) : (gx rd).SharedClosed ∧ ¬ ClosedStaleToo (gx rd) := by
  refine ⟨fun y oy x hy hu _ _ hlt => ?_, fun h => ?_⟩
  · have hm := mem_of_lookup_eq_some hy
    simp only [lx, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change ([InFlight.stale 0x100 0x200]).count (.stale 0x100 x) < ([0x200] : List Nat).count x at hlt
      by_cases e : x = 0x200
      · subst e; exact absurd hlt (by decide)
      · simp [List.count_cons] at hlt
    · exact absurd hu (by decide)
  · obtain ⟨ox, hx, hs⟩ := h 0x100 _ 0x200 rfl (by decide) (by simp [gx])
      (fun ⟨r, hr, _⟩ => by simp [gx] at hr) (show 0 < ([0x200] : List Nat).count 0x200 by decide)
    have hC : (gx rd).V.heap 0x200 = some (⟨1, 8, 0, 0⟩, .ctor [] []) := rfl
    rw [hC] at hx; cases hx; exact absurd hs (by decide)

/-! ## A chain with its middle alone shared -/

/-- `R → S → T`: `R` (`0x100`) and `T` (`0x300`) unshared, `S` (`0x200`)
multi-threaded. -/
def lc : List (Nat × Obj) :=
  [(0x100, (⟨1, 16, 1, 0⟩, .ctor [0x200] [])), (0x200, (⟨-1, 16, 1, 0⟩, .ctor [0x300] [])),
    (0x300, (⟨1, 8, 0, 0⟩, .ctor [] []))]

/-- The chain held by `R`'s one reference alone: `S` and `T` each counted
by their one incoming edge. -/
def gc (rd : ByteReader) : GState :=
  ⟨.ofHeap (.ofList lc), rd, heldOf [(0x100, 1)], [], [], [], [], [], [], []⟩

/-- **The chain `R → S → T` with `S` alone shared is not `SharedClosed`**,
though the global accounting admits it (`GlobalInv`): `S` is shared, off
the deletion list and unmarked, and its owning edge is to the unshared
`T`. A walk from `R` marks `R` alone (its `MarkSet`), skipping the shared
`S`, so it leaves `T` unshared. -/
theorem chain_not_closed (rd : ByteReader) :
    GlobalInv (gc rd).V (gc rd).held (gc rd).L (gc rd).D ∧
      ¬ (gc rd).SharedClosed ∧ MarkSet isUnshared (LeanHeap.ofList lc) 0x100 [0x100] := by
  refine ⟨show GlobalInv (.ofHeap (.ofList lc)) (heldOf [(0x100, 1)]) [] [] from
    ⟨globalCount_of_check (l := lc) (by decide), fun _ h => by cases h⟩, fun h => ?_, ?_⟩
  · obtain ⟨ox, hx, hs⟩ := h 0x200 _ 0x300 rfl (by decide) (by simp [gc])
      (fun ⟨r, hr, _⟩ => by simp [gc] at hr)
      (show ([] : List InFlight).count (.stale 0x200 0x300) < ([0x300] : List Nat).count 0x300 by decide)
    have hT : (gc rd).V.heap 0x300 = some (⟨1, 8, 0, 0⟩, .ctor [] []) := rfl
    rw [hT] at hx; cases hx; exact absurd hs (by decide)
  · have e : markClosure isUnshared (LeanHeap.ofList lc) 3
        (markStart isUnshared (LeanHeap.ofList lc) 0x100) = [0x100] := by decide
    exact e ▸ markSet_of_check (fuel := 3) (by decide)

end LeanObjectModelTests.SharedClosed
