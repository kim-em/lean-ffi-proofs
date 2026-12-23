/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# The retention an in-place update keeps (KEEPS)

One update throughout: a single-threaded array `0x200`, its one slot
holding the protected multi-threaded box `0x40`, stores `lean_box(0)`,
taking out the array's last stable edge to the box (`InPlaceUpdates`'s
`actDrop`). A second array `0x300` holds another reference to the box.
The frame-independent rule `UpdateStep` asked before KEEPS
(`UpdateKeepQ`) rejects the update whatever the frame; since KEEPS the
update's actor keeps each recorded level's retention (`UpdateKeeps`):

- **A surviving path is admitted**: an actor whose frame holds the box
  directly (`keeps_direct`), or holds `0x300` (`keeps_other_root`), keeps
  retaining the box after the drop; `UpdateKeepQ` fails for both
  (`not_keepQ_drop`). With no frame below the actor's, `UpdateKeeps` is
  `RetPolicy.Keeps` of the policy (`UpdateKeeps.iff_keeps`,
  `keeps_other_root`), and `UpdateKeepQ` stays false there.
- **A callee-only witness is rejected**: a callee whose frame holds the
  box directly, called from a caller whose frame holds the array alone
  (the callee's frame the caller's plus the box, `RunState.calleeHf`'s
  shape), keeps its own level (`callee_head_keeps`) and loses the
  caller's (`callee_loses_caller`): the caller, its frame restored,
  would no longer retain the box. The suspended level is checked.
- **The guard**: a level holding the updated object more than the
  actor's frame is not checked (`UpdateKeeps`'s `R y ≤ hf y`), so the
  bare form is below `RetPolicy.Keeps` without frames below the actor's
  (`guard_skips`); the actors' policies have them
  (`RetPolicy.FramesBelow`, which `UpdateKeeps.iff_keeps` needs).
-/

namespace LeanObjectModelTests.KeepsUpdate

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-- A single-threaded array of one slot, holding `w`. -/
def Arr (w : Nat) : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [w])

/-- The protected box, multi-threaded. -/
def B : Obj := (⟨-2, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

def lD : List (Nat × Obj) := [(0x40, B), (0x200, Arr 0x40), (0x300, Arr 0x40)]
def lD' : List (Nat × Obj) := [(0x40, B), (0x200, Arr 1), (0x300, Arr 0x40)]

def VD : AllocView := ⟨.ofList lD, [], [(0x40, 16), (0x200, 32), (0x300, 32)]⟩

def gD : GState := ⟨VD, readerOf lD, fun _ => 1, [], [], [], [], [], [], []⟩

def gD' : GState :=
  { gD with V := { VD with heap := VD.heap.set 0x200 (Arr 1) }, rd := readerOf lD',
            held := fun q => 1 + single 0x40 q }

/-- The box is protected and multi-threaded. -/
example : gD.V.heap 0x40 = some B ∧ B.1.rc < 0 := ⟨rfl, by decide⟩

theorem actDrop : UpdateAct (Arr 0x40) (Arr 1) (fun _ => 0) (single 0x40) := by
  have h := UpdateAct.store (o := Arr 0x40) (SlotStore.array (i := 0) (u := 0x40) (v := 1) rfl)
  simpa [Arr, ObjBody.refWord, IsScalar] using h

theorem writesD : WritesOnly (readerOf lD) (readerOf lD') 0x200 (Arr 0x40).extent := by
  intro x hx
  have hB : B.encode.length = 16 := by decide
  have h4 : (Arr 0x40).encode.length = 32 := by decide
  have h1 : (Arr 1).encode.length = 32 := by decide
  have he : (Arr 0x40).extent = 32 := by decide
  rw [he] at hx
  have hn : ¬ (0x200 ≤ x ∧ x < 0x200 + 32) := by omega
  simp only [readerOf, lD, lD', List.find?_cons, hB, h4, h1, hn, decide_false]

/-- The drop as an `UpdateStep` (structural since KEEPS). -/
theorem update_drop : UpdateStep A (· = 0x40) (fun _ => 0) (single 0x40) gD gD' 0x200 (Arr 0x40) (Arr 1) where
  obj := rfl
  act := actDrop
  guard := by simp [Obj.UpdateGuard, Arr]
  notQ := by decide
  notD := List.not_mem_nil
  noStale _ := rfl
  consumed_le _ := Nat.zero_le _
  recv := .inl (by decide)
  view := rfl
  held := funext fun q => by simp [gD', gD]
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writesD
  objAt _ := by decide
  padded _ _ _ h := by simp [Arr] at h

/-- **The rule before KEEPS rejects the drop**: the array's slot is its
last stable edge to the box (the box is the target itself). -/
theorem not_keepQ_drop : ¬ UpdateKeepQ (· = 0x40) gD (Arr 0x40) (Arr 1) := fun h =>
  h 0x40 (by decide) (by decide) 0x40 B rfl rfl (by decide) (.root rfl)

/-- After the drop the array reaches nothing: from `0x200` alone, a
stable path reaches only `0x200`. -/
theorem reach_from_arr {x : Nat} (h : StableReach (single 0x200) gD' x) : x = 0x200 := by
  induction h with
  | @root r hr =>
    by_cases e : r = 0x200
    · exact e
    · simp [single, e] at hr
  | @edge y z oy _ ho hlt _ ih =>
    subst ih
    simp only [LeanHeap.stable, Option.map_eq_some_iff] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := ho
    rw [show gD'.logHeap 0x200 = some (Arr 1) from rfl] at ho₀; cases ho₀
    simp [Arr, ObjBody.stable, ObjBody.refs, ObjBody.fields, IsScalar] at hlt

/-- An actor whose frame holds nothing retains nothing. -/
theorem not_reach_zero {g : GState} {x : Nat} (h : StableReach (fun _ => 0) g x) : False := by
  induction h with
  | root hr => exact absurd hr (by simp)
  | edge _ _ _ _ ih => exact ih

/-! ## A surviving path is admitted -/

/-- **An actor holding the box directly keeps retaining it**: `UpdateKeeps`
holds for the drop, which `UpdateKeepQ` rejects (`not_keepQ_drop`). -/
theorem keeps_direct :
    UpdateStep A (· = 0x40) (fun _ => 0) (single 0x40) gD gD' 0x200 (Arr 0x40) (Arr 1) ∧
      UpdateKeeps 0x200 (single 0x40) [((· = 0x40), single 0x40)] gD gD' ∧
      ¬ UpdateKeepQ (· = 0x40) gD (Arr 0x40) (Arr 1) := by
  refine ⟨update_drop, fun P R hm _ a _ hP _ _ _ => ?_, not_keepQ_drop⟩
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  subst hP
  exact .root (by decide)

/-- **An actor holding the other array keeps retaining the box through
it**, and with no frame below its own `UpdateKeeps` is the policy's
`RetPolicy.Keeps` (`UpdateKeeps.iff_keeps`). -/
theorem keeps_other_root :
    UpdateKeeps 0x200 (single 0x300) [((· = 0x40), single 0x300)] gD gD' ∧
      RetPolicy.Keeps [((· = 0x40), single 0x300)] gD gD' := by
  have h : UpdateKeeps 0x200 (single 0x300) [((· = 0x40), single 0x300)] gD gD' := by
    intro P R hm _ a _ hP _ _ _
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    subst hP
    exact .edge (y := 0x300) (.root (by decide))
      (LeanHeap.stable_eq_some (show gD'.logHeap 0x300 = some (Arr 0x40) from rfl)) (by decide) trivial
  exact ⟨h, (UpdateKeeps.iff_keeps (RetPolicy.FramesBelow.nil _)).mp h⟩

/-! ## A callee-only witness is rejected -/

/-- The callee's frame: the caller's (`0x200`) and a direct reference to
the box. -/
def hfC : Nat → Nat := fun q => single 0x200 q + single 0x40 q

/-- The callee's policy: its own level over the caller's. -/
def ΦC : RetPolicy := [((· = 0x40), hfC), ((· = 0x40), single 0x200)]

/-- The callee's frame is above the caller's. -/
theorem framesBelowC : RetPolicy.FramesBelow hfC [((· = 0x40), single 0x200)] := by
  intro P R hm q
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨-, rfl⟩ := hm
  exact Nat.le_add_right _ _

/-- **The head-only rule admits the drop**: the callee's own level keeps
retaining the box, through its direct reference. -/
theorem callee_head_keeps : UpdateKeeps 0x200 hfC [((· = 0x40), hfC)] gD gD' := by
  intro P R hm _ a _ hP _ _ _
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  subst hP
  exact .root (by decide)

/-- **The full rule rejects it**: before the drop the caller's frame
retains the box through the array, after it the caller's frame reaches
nothing; neither `UpdateKeeps` over the callee's policy nor the policy's
`RetPolicy.Keeps` holds (`UpdateKeeps.iff_keeps`, the frames below). -/
theorem callee_loses_caller :
    StableReach (single 0x200) gD 0x40 ∧ ¬ StableReach (single 0x200) gD' 0x40 ∧
      ¬ UpdateKeeps 0x200 hfC ΦC gD gD' ∧ ¬ RetPolicy.Keeps ΦC gD gD' := by
  have hr : StableReach (single 0x200) gD 0x40 :=
    .edge (y := 0x200) (.root (by decide))
      (LeanHeap.stable_eq_some (show gD.logHeap 0x200 = some (Arr 0x40) from rfl)) (by decide) trivial
  have hn : ¬ StableReach (single 0x200) gD' 0x40 := fun h => absurd (reach_from_arr h) (by decide)
  have hk : ¬ UpdateKeeps 0x200 hfC ΦC gD gD' := fun h =>
    hn (h _ _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) 0x40 B rfl rfl (by decide) hr)
  exact ⟨hr, hn, hk, fun h => hk ((UpdateKeeps.iff_keeps framesBelowC).mpr h)⟩

/-! ## The guard -/

/-- **A level holding the updated object more than the actor is not
checked**: an actor whose frame holds nothing, over a level holding the
array, meets `UpdateKeeps` while the level loses the box; its policy is
not `RetPolicy.FramesBelow` its frame, as `UpdateKeeps.iff_keeps`
needs. -/
theorem guard_skips :
    UpdateKeeps 0x200 (fun _ => 0) [((· = 0x40), fun _ => 0), ((· = 0x40), single 0x200)] gD gD' ∧
      ¬ RetPolicy.Keeps [((· = 0x40), fun _ => 0), ((· = 0x40), single 0x200)] gD gD' ∧
      ¬ RetPolicy.FramesBelow (fun _ => 0) [((· = 0x40), single 0x200)] := by
  refine ⟨fun P R hm hR a _ _ _ _ hr => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact (not_reach_zero hr).elim
    · exact absurd hR (by decide)
  · obtain ⟨-, hn, -⟩ := callee_loses_caller
    exact hn (h _ _ (List.mem_cons_of_mem _ List.mem_cons_self) 0x40 B rfl rfl (by decide)
      callee_loses_caller.1)
  · exact absurd (h _ _ List.mem_cons_self 0x200) (by decide)

end LeanObjectModelTests.KeepsUpdate
