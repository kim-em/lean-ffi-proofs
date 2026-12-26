/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.StaleInc
import LeanObjectModelTests.RelyAccounting
import LeanObjectModelTests.PendingEdge

/-!
# Tests for the split relations (OPSPLIT 3, part 2)

- **A copy's owed slot is settled alone** (`WriterSel`): a copy writer
  owing one slot settles it (`sel_copy_one`); one owing two has no
  settling step (`sel_copy_two`); a fill at its cursor's end settles all
  its slots or a chunk of `LEAN_RC_INC_MAX` (`sel_fill_all`,
  `sel_fill_chunk`), nothing before its end (`sel_fill_early`).
- **Copies kept whole** (`PrimX.copyArray`): the shared copy whose
  element is frozen at `LEAN_RC_STICKY` (`StaleInc.CopyF`, both increments
  skipped) is a whole step (`copyX_frozen`); the shared copy whose element
  is at `-2`, shared and unfrozen (`RelyAccounting.Copy`), is not
  (`copy_live_not_whole`): its increments are an edge writer's, a test
  each.
- **The call's writers are the ones it starts** (`GState.callW`,
  `GState.keepW`, on `PendingEdge`'s fixture). Another thread's copier
  into `0x100` finishes (`PendingEdge.finish_step`) with `0x100` not the
  call's (`finish_not_call`, `keep_finish`); the call then starts a
  writer of its own at the same address (`start_reuse`), which is the
  call's (`callW_reuse`). While the other thread's copier is in flight,
  an own step changing it is not the call's (`callW_store_other`): an
  `OwnStepS.writer` step on it has no attribution (`own_store_other`).
- **The other threads leave the call's writers alone**
  (`OtherStepT.callWriters`): the finish of a writer at an address the
  call's (`cw = (· = 0x100)`) is no `OtherStepT` step
  (`finish_call_rejected`), though it is the other threads' operation
  step (`EnvStepP.pending`, `finish_env`), as the merged relation
  takes every writer's.
- **A direct check's target is reached through fixed slots**
  (`CallStableReach`): through a shared ref's word the call reaches the
  target (`ref_path`, `CallAccessible`) but by no fixed slot
  (`ref_path_not_stable`), and another thread's swap of the word takes the
  path away (`ref_path_gone`); through a box's field the path is fixed and
  survives the swap (`box_path_stable`). Another thread's check through a
  shared ref's word is no `OtherStepT` step (`env_word_check_rejected`,
  `OtherStepT.checkAccess`), though the ref's word reaches the target
  (`word_other`).
-/

namespace LeanObjectModelTests.SplitRuns

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-! ## A copy's owed slot is settled alone -/

def wc (out : List Nat) : EdgeWriter := ⟨0x100, .copy 0x500, 2, 2, out⟩

theorem sel_copy_one : WriterSel (wc [1]) 1 :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩

theorem sel_copy_two (k : Nat) : ¬ WriterSel (wc [0, 1]) k := fun h => by
  have := (h.2.2.1 0x500 rfl).2
  simp [wc] at this

def wf (cursor : Nat) (out : List Nat) : EdgeWriter := ⟨0x100, .fill 0x40, 3, cursor, out⟩

theorem sel_fill_all : WriterSel (wf 3 [0, 1, 2]) 3 :=
  ⟨by decide, Nat.le_refl _, fun _ h => (by cases h), fun _ _ => ⟨rfl, .inl rfl⟩⟩

theorem sel_fill_chunk : WriterSel (wf 3 (List.replicate (Layout.rcIncMax + 1) 0)) Layout.rcIncMax :=
  ⟨by decide, by simp [wf], fun _ h => (by cases h), fun _ _ => ⟨rfl, .inr rfl⟩⟩

theorem sel_fill_early (k : Nat) : ¬ WriterSel (wf 2 [0, 1]) k := fun h => by
  have := (h.2.2.2 0x40 rfl).1
  simp [wf] at this

/-! ## Copies kept whole -/

section Frozen
open LeanObjectModelTests.StaleInc LeanObjectModelTests.StaleInc.CopyF

/-- The copy whose element is frozen at `LEAN_RC_STICKY`: no element at a
shared, unfrozen count, so a whole step (`PrimX.copyArray`). -/
theorem copyX_frozen : PrimX A (single 0x500) (single 0xa00) g V' rd' (L₀ ++ L₂) :=
  .copyArray (s := g) (own := own) copyPre
    (fun o ho => .inr fun x _ ⟨ox, hx, h1, _⟩ => by
      have e : (V.heap 0x500) = some (arr2 (-2) 0x800) := rfl
      change V.heap 0x500 = some o at ho
      rw [e] at ho; cases ho
      have hm : x = 0x800 := by
        simp only [arr2, ObjBody.elems, List.mem_cons, List.not_mem_nil, or_false] at *
        rcases ‹x = 0x800 ∨ x = 0x800› with h | h <;> exact h
      subst hm
      have e' : V.heap 0x800 = some (ArrayGlobal.sarr S) := rfl
      change V.heap 0x800 = some ox at hx
      rw [e'] at hx; cases hx
      exact absurd h1 (by decide))
    hext hrange run (fun x hx => ⟨0x800, .inl (by simpa [L₂] using hx)⟩)
    (fun o ho h => by cases ho; exact absurd h (by decide)) skips

end Frozen

section Live
open LeanObjectModelTests.RelyAccounting.Copy

/-- The copy whose element is at `-2`, shared and unfrozen: not a whole
step (`PrimX.copyArray`'s premise fails), its element increments an edge
writer's. -/
theorem copy_live_not_whole :
    ¬ ∀ o, g.V.heap 0x500 = some o → o.1.rc = 1 ∨ ∀ x ∈ o.2.elems, ¬ g.SharedLive x := fun h => by
  rcases h (arr2 (-2) 0x800) rfl with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1 0x800 (by simp [arr2, ObjBody.elems]) ⟨_, rfl, by decide, by decide⟩

end Live

/-! ## The call's writers are the ones it starts -/

section Attribution
open LeanObjectModelTests.PendingEdge

/-- The other thread's copier at `0x100`, its slot resolved, finishes: the
call's writers (`[]`) after it are none. -/
theorem keep_finish : gF.keepW [] = [] := by decide

theorem finish_not_call : (0x100 : Nat) ∉ ([] : List Nat) := List.not_mem_nil

/-- The call's own writer, started at the address the finished copier used. -/
def Wc : EdgeWriter := ⟨0x100, .copy 0x500, 1, 0, []⟩

def gC : GState := { gF with pend := [.writer Wc] }

/-- **The call's start at the reused address is the call's.** -/
theorem callW_reuse : gF.callW [] gC = [0x100] := by decide

theorem start_reuse : (fun d => d ∈ ([] : List Nat) ∨ d ∈ gF.callW [] gC) 0x100 := by
  rw [callW_reuse]; exact .inr List.mem_cons_self

/-- An own step changing the other thread's copier in flight (its slot
resolved): the address had a writer before the step, so it is not the
call's. -/
theorem callW_store_other : g₀.callW [] gR = [] := by decide

theorem own_store_other :
    ¬ ∃ w, PendingOp.writer WR = .writer w ∧
      (fun d => d ∈ ([] : List Nat) ∨ d ∈ g₀.callW [] gR) w.dst := by
  rintro ⟨w, e, hw⟩
  cases e
  rw [callW_store_other] at hw
  simp at hw

end Attribution

/-! ## The other threads leave the call's writers alone -/

section CallWriters
open LeanObjectModelTests.PendingEdge

def sF : RunState := ⟨gF, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- The copier's finish is the other threads' operation step. -/
theorem finish_env {Ψ : RetPolicy} {Q' P : Nat → Prop} {hf' : Nat → Nat} :
    EnvStepP A Ψ Q' P hf' (fun _ => 0) (fun _ => 0) gR gF :=
  .pending finish_step fun x w b l h => absurd (by simp [gF, gR]) h

/-- At a destination the call's, no other thread's step finishes it. -/
theorem finish_call_rejected {Ψ : RetPolicy} {Q' P : Nat → Prop} {t : Nat} {hf' c p : Nat → Nat} :
    ¬ OtherStepT A Ψ Q' P t (· = 0x100) hf' c p sR sF := fun h => by
  have := h.callWriters WR rfl
  revert this; decide

end CallWriters

/-! ## A direct check's target: a stable path, not a shared ref's word -/

section Stable
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup)

/-- A shared ref holding the word `w`. -/
def refO (w : Nat) : Obj := (⟨-1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [w])

/-- A box of the target, and the target, a shared box. -/
def boxO : Obj := (⟨1, 8, 0, 0⟩, .ctor [0x40] [])

theorem refO_shared (w : Nat) : isUnshared (refO w).1.rc = false := by
  simp only [refO]; decide

def lst (w : Nat) : List (Nat × Obj) := [(0x200, refO w), (0x100, boxO), (0x40, RelySteps.box (-1))]

/-- The call holds the ref only (`mineR`) or the box only (`mineB`); the ref
holds the target, then another thread swaps its word to `0x300`. -/
def st (w : Nat) (mine : Nat → Nat) : RunState :=
  ⟨⟨⟨.ofList (lst w), [], []⟩, fun _ => none, heldOf [(0x200, 2), (0x100, 1), (0x40, 2)], [], [], [], [],
    [], [], []⟩, mine, fun _ => False, fun _ => False, none⟩

def mineR : Nat → Nat := heldOf [(0x200, 1)]
def mineB : Nat → Nat := heldOf [(0x100, 1)]

/-- Through the ref's word the call reaches the target, -/
theorem ref_path : CallAccessible (fun _ => 0) (st 0x40 mineR) 0x40 :=
  .edge (y := 0x200) (o := refO 0x40) (.root (.inl (by decide))) rfl (by decide) trivial

/-- but not by a fixed slot: the ref's word is no stable path (another
thread may swap it before the add), -/
theorem ref_path_not_stable : ¬ CallStableReach (fun _ => 0) (st 0x40 mineR) 0x40 := by
  suffices h : ∀ x, CallStableReach (fun _ => 0) (st 0x40 mineR) x → x = 0x200 by
    intro hx; exact absurd (h _ hx) (by decide)
  intro x hx
  induction hx with
  | root hr =>
    rename_i a
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · by_cases e : a = 0x200
      · exact e
      · exfalso; revert hr; simp [st, mineR, heldOf, e]
    · exfalso
      have hm := mem_of_lookup ho
      simp only [lst, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e <;> cases e <;> revert h0 <;> decide
  | edge _ hy hlt _ ih =>
    subst ih
    change (LeanHeap.ofList (lst 0x40)).fixed 0x200 = _ at hy
    simp only [LeanHeap.fixed] at hy
    rw [show LeanHeap.ofList (lst 0x40) 0x200 = some (refO 0x40) from rfl] at hy
    cases hy
    exfalso; revert hlt; simp only [refO_shared, Bool.false_eq_true, ↓reduceIte]
    simp [refO, ObjBody.fixed, ObjBody.refs]

/-- and the swap takes the path away. -/
theorem ref_path_gone : ¬ CallStableReach (fun _ => 0) (st 0x300 mineR) 0x40 ∧
    (st 0x300 mineR).g.V.heap 0x200 = some (refO 0x300) := by
  refine ⟨fun hx => ?_, rfl⟩
  suffices h : ∀ x, CallStableReach (fun _ => 0) (st 0x300 mineR) x → x = 0x200 by
    exact absurd (h _ hx) (by decide)
  intro x hx
  induction hx with
  | root hr =>
    rename_i a
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · by_cases e : a = 0x200
      · exact e
      · exfalso; revert hr; simp [st, mineR, heldOf, e]
    · exfalso
      have hm := mem_of_lookup ho
      simp only [lst, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e <;> cases e <;> revert h0 <;> decide
  | edge _ hy hlt _ ih =>
    subst ih
    change (LeanHeap.ofList (lst 0x300)).fixed 0x200 = _ at hy
    simp only [LeanHeap.fixed] at hy
    rw [show LeanHeap.ofList (lst 0x300) 0x200 = some (refO 0x300) from rfl] at hy
    cases hy
    exfalso; revert hlt; simp only [refO_shared, Bool.false_eq_true, ↓reduceIte]
    simp [refO, ObjBody.fixed, ObjBody.refs]

/-- **A stable path survives the swap**: the call holding the box reaches
the target through the box's field, before and after. -/
theorem box_path_stable (w : Nat) : CallStableReach (fun _ => 0) (st w mineB) 0x40 :=
  .edge (y := 0x100) (o := (boxO.1, if isUnshared boxO.1.rc then boxO.2 else boxO.2.fixed))
    (.root (.inl (by simp [st, mineB, heldOf]))) rfl
    (by simp [st, boxO, isUnshared, ObjBody.refs, ObjBody.fields, IsScalar]) trivial

example : CallStableReach (fun _ => 0) (st 0x40 mineB) 0x40 ∧ CallStableReach (fun _ => 0) (st 0x300 mineB) 0x40 :=
  ⟨box_path_stable _, box_path_stable _⟩

/-- **Another thread's direct check through fixed slots is admitted**
(`OtherStepT.checkAccess`'s first disjunct): holding the box `0x100`, the
other threads reach the target through its field, a fixed slot. -/
theorem env_box_stable : OtherStableReach (fun _ => 0) (st 0x40 fun _ => 0) 0x40 :=
  .edge (y := 0x100) (o := (boxO.1, if isUnshared boxO.1.rc then boxO.2 else boxO.2.fixed))
    (.root (.inl (by decide))) rfl
    (by simp [st, boxO, isUnshared, ObjBody.refs, ObjBody.fields, IsScalar]) trivial

def stC : RunState := ⟨{ (st 0x40 fun _ => 0).g with pend := [.staleCheck 2 0x40] }, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

theorem env_box_check_access : ∀ t' a,
    (st 0x40 fun _ => 0).g.pend.count (.staleCheck t' a) < stC.g.pend.count (.staleCheck t' a) →
    OtherStableReach (fun _ => 0) (st 0x40 fun _ => 0) a ∨
      ∃ w ∈ (st 0x40 fun _ => 0).g.writers, ¬ (fun _ => False) w.dst ∧
        w.CheckReady (st 0x40 fun _ => 0).g a := fun t' a h => by
  have e : PendingOp.staleCheck t' a = .staleCheck 2 0x40 := Classical.byContradiction fun hne => by
    have hb : (PendingOp.staleCheck 2 0x40 == PendingOp.staleCheck t' a) = false :=
      beq_false_of_ne (Ne.symm hne)
    have hc : stC.g.pend.count (.staleCheck t' a) = 0 := by
      show [PendingOp.staleCheck 2 0x40].count _ = 0
      rw [List.count_cons, hb]; simp
    omega
  cases e
  exact .inl env_box_stable

/-! ### Another thread's check through a shared ref's word -/

/-- Another thread holds the shared ref; the target's one reference is the
ref's word. -/
def lsw : List (Nat × Obj) := [(0x200, refO 0x40), (0x40, RelySteps.box (-1))]

def sw : RunState :=
  ⟨⟨⟨.ofList lsw, [], []⟩, fun _ => none, heldOf [(0x200, 1)], [], [], [], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- Its test on the target, recorded. -/
def swC : RunState := ⟨{ sw.g with pend := [.staleCheck 1 0x40] }, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

/-- Through the ref's word the other threads reach the target, -/
theorem word_other : OtherAccessible (fun _ => 0) sw 0x40 :=
  .edge (y := 0x200) (o := refO 0x40) (.root (.inl (by decide))) rfl (by decide) trivial

/-- but not by a fixed slot, -/
theorem word_not_stable : ¬ OtherStableReach (fun _ => 0) sw 0x40 := by
  suffices h : ∀ x, OtherStableReach (fun _ => 0) sw x → x = 0x200 by
    intro hx; exact absurd (h _ hx) (by decide)
  intro x hx
  induction hx with
  | root hr =>
    rename_i a
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · by_cases e : a = 0x200
      · exact e
      · exfalso; revert hr; simp [sw, heldOf, e]
    · exfalso
      have hm := mem_of_lookup ho
      simp only [lsw, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> revert h0 <;> decide
  | edge _ hy hlt _ ih =>
    subst ih
    change (LeanHeap.ofList lsw).fixed 0x200 = _ at hy
    simp only [LeanHeap.fixed] at hy
    rw [show LeanHeap.ofList lsw 0x200 = some (refO 0x40) from rfl] at hy
    cases hy
    exfalso; revert hlt; simp only [refO_shared, Bool.false_eq_true, ↓reduceIte]
    simp [refO, ObjBody.fixed, ObjBody.refs]

/-- **so no other thread's step opens a check through a shared ref's word**
(`OtherStepT.checkAccess`): a word read from a shared ref comes with its own
reference, the get window's (`lean_st_ref_get`, io.cpp:1531-1545), whose
increment is a pending one (`PendStepX.getCheck`), not a check. -/
theorem env_word_check_rejected {Ψ : RetPolicy} {Q P : Nat → Prop} {c p : Nat → Nat} :
    ¬ OtherStepT A Ψ Q P 0 (fun _ => False) (fun _ => 0) c p sw swC := fun h => by
  rcases h.checkAccess 1 0x40 (by decide) with h | ⟨_, hw, -⟩
  · exact word_not_stable h
  · exact absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil)

end Stable

end LeanObjectModelTests.SplitRuns
