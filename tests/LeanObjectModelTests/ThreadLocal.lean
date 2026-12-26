/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkSplit
import LeanObjectModelTests.CallLift
import LeanObjectModelTests.EnvStepP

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
  thread-local. So `CallLift.disc_of` takes `htl` (`disc_of_needs_htl`:
  its merged statement is false), `EnvStepP.discipline_of_old` takes it
  as a premise (`discipline_of_old_needs_htl`), and `Discipline.step`
  takes it (`step_needs_htl`: its premises are facts of the post-state,
  which do not give the field, so the merged statement is false).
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
    fun q => if q = 0x100 then 1 else 0, fun _ => False, fun _ => False, none⟩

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

/-! ## `Discipline.step` without `htl` is false

No premise of `Discipline.step` relates `s.mine` to `s'.mine`, and those
comparing the two heaps (`hmv`, `hshape`, `hkeep`) are about `Q` alone,
vacuous here (`Q` empty); so the pre-state's discipline does not give the
post-state's `threadLocal`: from `κ2₀`, where the call holds both
references to `0x100` (a state of the discipline, `disc₀`), to `κ2`,
where it holds one and another thread the other (the call handing a
reference to another thread without marking it), every premise but
`htl` holds and the conclusion's discipline fails
(`count2_not_threadLocal`). So the merged statement, copied verbatim
(`OldDisciplineStep`), is false (`step_needs_htl`). The merged
`DisciplineP.step` is not the same statement at `P = ⊥` (its `hM`
differs, it admits a `LentMark` alternative and concludes a disjunctive
count), but the merged `Discipline.step` was derived from it
(`Discipline.step`'s proof), so it is false too. -/

/-- The call holds both references to `0x100`. -/
def κ2₀ : RunState := { κ2 with mine := fun q => if q = 0x100 then 2 else 0 }

theorem disc₀ : Discipline (fun _ => False) (fun _ => 0) κ2₀ :=
  CallLift.disc_of (g := κ2.g) count2_inv.1
    (fun q => by simp only [κ2, heldOf, l2]; split <;> simp_all [List.lookup]) rfl rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

set_option linter.unusedVariables false in
/-- `Discipline.step` as merged before THREADLOCAL, verbatim. -/
def OldDisciplineStep : Prop :=
    ∀ {Q : Nat → Prop} {hf : Nat → Nat} {Q₀ : Nat → Prop} {s s' : RunState} (hd : Discipline Q hf s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hinv' : s'.g.Inv)
    (hQD : ∀ a, Q a → a ∉ s'.g.D)
    (hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q)
    (hcom : ∀ q,
      s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s'.g.L.count (.incPending q) ≤
        s'.g.held q)
    (hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      CountMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0))
    (hshape : ∀ a o o', Q₀ a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2))
    (hkeep : ∀ a o, Q₀ a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a)
    (hret : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 →
      (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a)
    (howned : ∀ a o, Q a → s'.g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ Accessible hf s' a ∧ ¬ DelAccess s' a)
    (hsrc : ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ¬ Visible hf s' y)
    (hsh' : s'.g.DelShape)
    (htok : (∀ b, s'.mineTok b → ¬ s'.hfTok b) ∧
      ∀ b, s'.mineTok b ∨ s'.hfTok b → b ∈ s'.g.raw ++ s'.g.resv)
    (hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧
      (¬ s'.g.CallReserved x → ¬ Q x) ∧ x ∉ s'.g.D)
    (hmkd : ∀ r ∈ s'.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res)
    (hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome)
    (hdisj : (s'.g.marks.flatMap Marking.res).Nodup)
    (hmh : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q)
    (hpriv : ∀ x, s'.g.Reserved x → ¬ OtherAccessible hf s' x ∧ ¬ DelAccess s' x)
    (hmsh : ∀ x, s'.g.Marked x → ∃ o, s'.g.V.heap x = some o ∧ isUnshared o.1.rc = false)
    (hpend : PendingEdgesWF hf s')
    (hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ (¬ s'.g.CallReserved x → ¬ Q x) ∧
        x ∉ s'.g.D ∧ ¬ OtherAccessible hf s' x)
    (hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q)
    (hcmk : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x)
    (hone : (s'.g.marks.filter (·.byCall)).length ≤ 1)
    (hpw : s'.g.PendingWF) (hpp : ∀ x, s'.g.PendReach x → ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x)
    (hlw : s'.g.LedgerWF) (hwq : ∀ x w b l, .refGet x w b l ∈ s'.g.pend → ¬ Q x)
    (hsc : s'.g.SharedClosed),
    Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc

/-- **The merged `Discipline.step` is false with the field**: its
premises hold from `κ2₀` to `κ2`, and `κ2` is not thread-local. -/
theorem step_needs_htl : ¬ OldDisciplineStep := fun h => by
  have hle : ∀ q, κ2.mine q ≤ κ2.g.held q := count2_inv.2.1
  have := h (Q := fun _ => False) (hf := fun _ => 0) (Q₀ := fun _ => False) (s := κ2₀) (s' := κ2)
    disc₀ (fun _ h => h) (fun _ h => h.elim) count2_inv.1 (fun _ h => h.elim)
    (fun q => by have := hle q; omega)
    (RunState.committed_of_nil rfl hle rfl fun _ => rfl)
    (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim) (fun _ _ h => absurd h (by simp [κ2]))
    (.empty rfl rfl)
    ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => nomatch h)
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) List.nodup_nil
    (RunState.markHeld_le_of_nil rfl hle)
    (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (fun _ h => absurd h (GState.not_marked_nil rfl _))
    (.of_nil rfl fun _ _ => rfl)
    (fun _ h => absurd h (GState.not_marked_nil rfl _))
    ((GState.callIdle_nil rfl).callParked_le _) (GState.callIdle_nil rfl).callMark
    (GState.callIdle_nil rfl).callOne
    (GState.PendingWF.nil rfl (fun _ => rfl) rfl) (GState.pendPublic_nil rfl)
    GState.ledgerWF_of_clean (GState.winNotQ_of_nil rfl) (GState.sharedClosed_of_ofList _)
  exact count2_not_threadLocal this.2.1.threadLocal

/-! ## `CallLift.disc_of` and `EnvStepP.discipline_of_old` without `htl`

Both are false with the field, at `κ2`: `disc_of`'s merged premises
hold there (`count2_inv`), and the old discipline (`DisciplineOld`, the
copy without `threadLocal`) holds there too (`oldκ2`). -/

set_option linter.unusedVariables false in
/-- `CallLift.disc_of` as merged before THREADLOCAL, verbatim. -/
def OldDiscOf : Prop :=
  ∀ {g : GState} {mine : Nat → Nat} (hinv : g.Inv) (hle : ∀ q, mine q ≤ g.held q)
    (hD : g.D = []) (hdels : g.dels = []) (hm : g.marks = [])
    (hst : ∀ y x, g.L.count (.stale y x) = 0) (he : ∀ r a, g.L.count (.edgeInc r a) = 0)
    (hp : g.pend = []) (hi : ∀ a, g.L.count (.incPending a) = 0)
    (hlw : g.LedgerWF) (hsc : g.SharedClosed),
    Discipline (fun _ => False) (fun _ => 0) ⟨g, mine, fun _ => False, fun _ => False, none⟩

theorem disc_of_needs_htl : ¬ OldDiscOf := fun h =>
  count2_not_threadLocal (h (g := κ2.g) (mine := κ2.mine) count2_inv.1 count2_inv.2.1 rfl rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ => rfl) GState.ledgerWF_of_clean
    (GState.sharedClosed_of_ofList _)).threadLocal

/-- The old discipline at `κ2`. -/
theorem oldκ2 : EnvStepP.DisciplineOld (fun _ => False) (fun _ => 0) κ2 where
  inv := count2_inv.1
  markHeld_le := RunState.markHeld_le_of_nil rfl count2_inv.2.1
  committed := RunState.committed_of_nil rfl count2_inv.2.1 rfl fun _ => rfl
  pendWF := GState.PendingWF.nil rfl (fun _ => rfl) rfl
  pendPublic := GState.pendPublic_nil rfl
  ledgerWF := GState.ledgerWF_of_clean
  winNotQ := GState.winNotQ_of_nil rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [κ2])
  pendingEdge := .of_nil rfl fun _ _ => rfl
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => (by rcases h with h | h <;> exact h.elim)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := nomatch h
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem discipline_of_old_needs_htl :
    ¬ ∀ {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}, EnvStepP.DisciplineOld Q hf s → Discipline Q hf s :=
  fun h => count2_not_threadLocal (h oldκ2).threadLocal

/-! ## Over `Accessible`: a foreign marking's finish -/

def lf : List (Nat × Obj) := [(0x100, leaf 2), (0x200, leaf (-1))]

def Vf : AllocView := .ofHeap (.ofList lf)

/-- The other thread's references: its parked one to `0x100` and its
one to `0x200`, parked by its marking. -/
def hfh : Nat → Nat := fun q => if q = 0x100 then 2 else if q = 0x200 then 1 else 0

def parked : Nat → Nat := fun q => if q = 0x100 then 1 else if q = 0x200 then 1 else 0

/-- Another thread's marking of `0x200`, done, parking its references. -/
def rf : Marking :=
  { root := 0x200, res := [0x200], todo := [], cap := markWorklistInline, reqs := [], done := [0x200],
    parked := parked }

def gf (rd : ByteReader) : GState := ⟨Vf, rd, hfh, [], [], [], [], [], [rf], []⟩

def gf' (rd : ByteReader) : GState := { gf rd with marks := [] }

def σf (rd : ByteReader) : RunState := ⟨gf rd, fun q => if q = 0x100 then 1 else 0, fun _ => False, fun _ => False, none⟩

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
    fun q => if q = 0x200 then 1 else 0, fun _ => False, fun _ => False, none⟩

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
