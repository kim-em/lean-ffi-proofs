/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkSplit

/-!
# The thread-local discipline's scope

`RunState.ThreadLocal` (the `Discipline` field `threadLocal`) asks of an
unshared object the call reaches (`CallAccessible`) that no other
reference of the threads (`Accessible`) and no deletion (`DelAccess`)
reaches it.

- It is a real constraint, not implied by the rest of the discipline
  (`count2_not_threadLocal`): an edgeless object at single-threaded
  count 2, one reference the call's and the other another thread's, is
  a state the global accounting admits (`count2_inv`) and that every
  premise of `CallLift.disc_of` but its new `htl` admits, and it is not
  thread-local. So `CallLift.disc_of` takes `htl`, and
  `EnvStepP.discipline_of_old` takes it as a premise.
- It is stated over `Accessible`, not over the narrower
  `OtherAccessible`, which leaves out the markings' parked references
  (`finish_breaks_other`): another thread's marking of an unrelated
  shared leaf `y`, parking its reference to `x` (single-threaded, at
  count 2, the other reference the call's), finishes
  (`MarkSplit.finish`); before it `x` is not `OtherAccessible`, after
  it it is, and `x` stays unshared and the call's. The narrow form
  would hold before the step and fail after it; the field rejects the
  state before it (`x` is `Accessible`: the parked reference is
  another thread's).
- A shared object is outside its scope (`lent_shared`, a check of the
  field's scope at a state of the global accounting): a multi-threaded
  object the call holds and another thread holds too is reached by the
  other threads while the field holds. This is why `DisciplineP` needs
  no carve-out for its write permission `P`: a write `P` permits another
  thread on a protected object is of a shared target
  (`OtherStepP.frame`, `SharedWrite`), and a lent object the call has
  published is shared (`OwnStepPublishes.published`).
-/

namespace LeanObjectModelTests.ThreadLocal

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark
open LeanObjectModelTests.MarkSplit

private abbrev A : AddrProfile := .aarch64_va48

/-- No object of the call. -/
private abbrev Q : Nat → Prop := fun _ => False

/-- An edgeless object at count `rc`. -/
def leaf (rc : Int) : Obj := (⟨rc, 8, 0, 0⟩, .ctor [] [])

/-! ## A real constraint: count 2, one reference another thread's -/

def l2 : List (Nat × Obj) := [(0x100, leaf 2)]

/-- The call holds one reference to `0x100`, another thread the other. -/
def κ2 : RunState :=
  ⟨⟨.ofHeap (.ofList l2), fun _ => none, heldOf [(0x100, 2)], [], [], [], [], [], [], []⟩,
    fun q => if q = 0x100 then 1 else 0, fun _ => False, fun _ => False⟩

/-- The state is one of the global accounting, the call's references
among the threads', with no deletion, marking, `stale` or attributed
entry: `CallLift.disc_of`'s premises but `htl`. -/
theorem count2_inv : κ2.g.Inv ∧ (∀ q, κ2.mine q ≤ κ2.g.held q) ∧ κ2.g.D = [] ∧
    κ2.g.dels = [] ∧ κ2.g.marks = [] ∧ (∀ y x, κ2.g.L.count (.stale y x) = 0) ∧
    (∀ r a, κ2.g.L.count (.edgeInc r a) = 0) :=
  ⟨⟨globalCount_of_check (l := l2) (by decide), fun _ h => nomatch h⟩,
    fun q => by simp only [κ2, heldOf, l2]; split <;> simp_all [List.lookup],
    rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Not thread-local**: the call reaches `0x100`, unshared, which the
other thread's reference reaches too. -/
theorem count2_not_threadLocal : ¬ κ2.ThreadLocal (fun _ => 0) := fun h =>
  (h 0x100 (leaf 2) (.root (.inl (by decide))) rfl (by decide)).1 (.root (.inl (by decide)))

/-! ## Over `Accessible`: a foreign marking's finish -/

def lf : List (Nat × Obj) := [(0x100, leaf 2), (0x200, leaf (-1))]

def Vf : AllocView := .ofHeap (.ofList lf)

/-- The other thread's references: its parked one to `0x100` and its
one to `0x200`, parked by its marking. -/
def hfh : Nat → Nat := fun q => if q = 0x100 then 2 else if q = 0x200 then 1 else 0

def parked : Nat → Nat := fun q => if q = 0x100 then 1 else if q = 0x200 then 1 else 0

/-- Another thread's marking of `0x200`, done, parking its references. -/
def rf : Marking := ⟨0x200, [0x200], [], markWorklistInline, [], [0x200], false, parked, false⟩

def gf (rd : ByteReader) : GState := ⟨Vf, rd, hfh, [], [], [], [], [], [rf], []⟩

def gf' (rd : ByteReader) : GState := { gf rd with marks := [] }

def σf (rd : ByteReader) : RunState := ⟨gf rd, fun q => if q = 0x100 then 1 else 0, fun _ => False, fun _ => False⟩

def σf' (rd : ByteReader) : RunState := { σf rd with g := gf' rd }

theorem wfF : ∃ rd, Vf.WF A rd := by
  obtain ⟨rd, hE, hW⟩ := HeapListOK.encodes_within (A := A) (l := lf) (by simp [lf]) (by decide)
  exact ⟨rd, hE, List.nodup_nil, by simp [Vf, AllocView.ofHeap], by simp [Vf, AllocView.ofHeap],
    by simp [Vf, AllocView.ofHeap], hW⟩

/-- No object of `lf` is persistent. -/
theorem lf_rc {x : Nat} {o : Obj} (h : Vf.heap x = some o) : o.1.rc ≠ 0 := by
  have h1 := mem_of_lookup (l := lf) h
  simp only [lf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

/-- **The narrow form breaks at a foreign finish**: the finish is a split
step; `0x100` is unshared and the call's before and after it, not
`OtherAccessible` before it and `OtherAccessible` after it; and the state
before it is not thread-local (`Accessible`). -/
theorem finish_breaks_other : ∃ rd, MarkSplit A Q (gf rd) (gf' rd) ∧
    CallAccessible (fun _ => 0) (σf rd) 0x100 ∧ CallAccessible (fun _ => 0) (σf' rd) 0x100 ∧
    (σf rd).g.V.heap 0x100 = some (leaf 2) ∧ (σf' rd).g.V.heap 0x100 = some (leaf 2) ∧
    isUnshared (leaf 2).1.rc = true ∧
    ¬ OtherAccessible (fun _ => 0) (σf rd) 0x100 ∧ OtherAccessible (fun _ => 0) (σf' rd) 0x100 ∧
    ¬ (σf rd).ThreadLocal (fun _ => 0) := by
  obtain ⟨rd, hV⟩ := wfF
  have ho : Vf.heap 0x200 = some (leaf (-1)) := rfl
  refine ⟨rd, .finish (i := 0) rfl rfl rfl (fun m hm => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun x h => h.elim (fun h => absurd h (GState.not_reserved_nil rfl x))
        fun h => absurd h (GState.not_marked_nil rfl x)) (by decide) rfl,
    .root (.inl (show 0 < 1 + 0 by decide)), .root (.inl (show 0 < 1 + 0 by decide)), rfl, rfl,
    by decide, ?_, .root (.inl (show 1 + 0 + 0 + 0 < 2 by decide)), fun h => ?_⟩
  · simp only [rf, List.mem_singleton] at hm; subst hm
    exact ⟨_, ho, hV.1.objAt ho, fun _ => rfl, fun b hb => by simp [leaf, ObjBody.refs, ObjBody.fields] at hb⟩
  · refine not_reach fun r hr => ?_
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · revert hr
      simp only [σf, gf, hfh, rf, GState.parkedHeld, GState.markHeld, GState.pendHeld, Marking.foreign]
      by_cases h1 : r = 0x100
      · subst h1; decide
      · by_cases h2 : r = 0x200
        · subst h2; decide
        · simp [h1, h2]
    · exact lf_rc ho h0
  · exact (h 0x100 (leaf 2) (.root (.inl (show 0 < 1 + 0 by decide))) rfl (by decide)).1
      (.root (.inl (show 1 + 0 < 2 by decide)))

/-! ## A shared object is outside the scope -/

def ll : List (Nat × Obj) := [(0x100, leaf 2), (0x200, leaf (-2))]

/-- `0x200`, multi-threaded at two references, one the call's and one
another thread's; `0x100`, single-threaded at two, both another
thread's. -/
def σl : RunState :=
  ⟨⟨.ofHeap (.ofList ll), fun _ => none, heldOf [(0x100, 2), (0x200, 2)], [], [], [], [], [], [], []⟩,
    fun q => if q = 0x200 then 1 else 0, fun _ => False, fun _ => False⟩

/-- **A shared object is out of scope** (a check of the field's scope, at
a state of the global accounting; no `Q` or `P` is involved): the call
reaches `0x200` and so does another thread through a reference it uses
(`OtherAccessible`), and the field holds, `0x200` being shared. -/
theorem lent_shared : σl.g.Inv ∧ CallAccessible (fun _ => 0) σl 0x200 ∧
    OtherAccessible (fun _ => 0) σl 0x200 ∧ isUnshared (leaf (-2)).1.rc = false ∧
    σl.ThreadLocal (fun _ => 0) :=
  ⟨⟨globalCount_of_check (l := ll) (by decide), fun _ h => nomatch h⟩, .root (.inl (by decide)),
    .root (.inl (by decide)), by decide, RunState.threadLocal_of_ofList ll⟩

end LeanObjectModelTests.ThreadLocal
