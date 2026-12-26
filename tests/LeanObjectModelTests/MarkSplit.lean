/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.Mark

/-!
# Split marking on small heaps

Non-vacuity of `MarkSplit` and of its realization (`MarkSplitRun.lean`),
on the heaps of the marking tests:

- a sticky reset run split, start, one iteration and finish: the
  iteration's ledger has the reset's correction, and the run realizes
  `MarkResults`' `ret` state (`MarkSplit.realize_ret`);
- a pause between a parent and its child: after the iteration that marks
  the parent, the parent's count reads shared, but the parent is
  `Marked`, so `GState.Sees` does not reach it and no `EnvStep` gains a
  slot to it in a shared object (`EnvStep.shares`); the walk resumed
  skips the shared sibling, marks the child and finishes, after which
  `GState.Sees` reaches the parent; no split step erases the record
  before the walk ends; the marking thread's parked
  reference is no other thread's to drop, and the child, reserved, is
  reached through no reference the other threads use;
- a caught failure: the iteration that makes the first growth request
  fails, the record is kept, failed, its objects reserved, the child
  reserved and not marked, no split step changes it, and the run
  realizes `MarkResults`' `failed` state (`MarkSplit.realize_failed`);
- the call's own marking (`OwnStepM.walk`, a `Marking.byCall` record):
  the sticky reset's start, iteration and finish as own steps, their run
  accounted with no logical change (each `MarkAccounted`), and the
  discipline kept across them, the record in progress parking the call's
  reference (`GState.callParked`) and the finish idle again.
-/

namespace LeanObjectModelTests.MarkSplit

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark

private abbrev A : AddrProfile := .aarch64_va48

/-- No object of the call: the split marking is the other threads'. -/
private abbrev Q : Nat → Prop := fun _ => False

/-- Owning reach stays within a set holding the roots and closed under
owning edges. -/
theorem reach_sub {H : LeanHeap} {L : List InFlight} {P roots S : Nat → Prop}
    (hr : ∀ r, roots r → S r)
    (he : ∀ y o x, S y → H y = some o → L.count (.stale y x) < o.2.refs.count x → S x) {x : Nat}
    (h : OwnedReach H L P roots x) : S x := by
  induction h with
  | root h => exact hr _ h
  | edge _ ho hlt _ ih => exact he _ _ _ ih ho hlt

/-- Nothing is reached from no root. -/
theorem not_reach {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} (hr : ∀ r, ¬ roots r)
    {x : Nat} : ¬ OwnedReach H L P roots x :=
  fun h => reach_sub (S := fun _ => False) (fun r h => hr r h) (fun _ _ _ h _ _ => h) h

/-- Records other than the `0`-th of one-record lists agree. -/
theorem one_other {r r' : Marking} : ∀ j, j ≠ 0 → [r'][j]? = [r][j]?
  | 0, h => absurd rfl h
  | _ + 1, _ => rfl

/-! ## A sticky reset, split -/

/-- The count `-LEAN_RC_STICKY_DROP`, which `lean_mark_mt` resets. -/
def cs : Int := 0x60000000

def hs : Nat → Nat := heldOf [(0x100, 0x60000000)]

def os : Obj := (⟨cs, 8, 0, 0⟩, .ctor [] [])

/-- The record `MarkSplit.start` appends for the lone object. -/
def rs0 : Marking := ⟨0x100, [0x100], [0x100], markWorklistInline, [], [], false, hs, false, none⟩

/-- The walk after its one iteration. -/
def ts1 : MarkWalk := os.2.markPushList.foldl MarkWalk.push
  ⟨(Vr cs).heap.setRc 0x100 (markMtRc os.1.rc), [], rs0.cap, rs0.reqs, rs0.done ++ [0x100]⟩

def rs1 : Marking := { rs0 with todo := ts1.todo, cap := ts1.cap, reqs := ts1.reqs, done := ts1.done }

def ss0 (rd : ByteReader) : GState := ⟨Vr cs, rd, hs, [], [], [], [], [], [], []⟩

def ss1 (rd : ByteReader) : GState := { ss0 rd with marks := [rs0] }

def Vs1 : AllocView := { Vr cs with heap := (Vr cs).heap.markRc [0x100] markMtRc }

def ss2 (rd' : ByteReader) : GState :=
  ⟨Vs1, rd', hs, [] ++ markResetLedger (Vr cs).heap [0x100] hs [] [0x100], [], [], [], [], [rs1], []⟩

def ss3 (rd' : ByteReader) : GState := { ss2 rd' with marks := [] }

theorem os_at : (Vr cs).heap 0x100 = some os := rfl

theorem wfS : ∃ rd, (Vr cs).WF A rd := by
  obtain ⟨rd, hE, hW⟩ := HeapListOK.encodes_within (A := A) (l := lr cs) (by simp [lr]) (by decide)
  exact ⟨rd, hE, List.nodup_nil, by simp [Vr, AllocView.ofHeap], by simp [Vr, AllocView.ofHeap],
    by simp [Vr, AllocView.ofHeap], hW⟩

theorem preS : MarkPre isUnshared 0x100 (Vr cs) := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := lr cs) ho
  simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1; simp

/-- **A sticky reset, split**: the start, the iteration that resets the
count (its ledger has the correction, `0x10000000`), and the finish are
split steps, and the start and iteration alone realize the sequential
contract's return. -/
theorem sticky : ∃ rd rd', MarkSplit A Q (ss0 rd) (ss1 rd) ∧ MarkSplit A Q (ss1 rd) (ss2 rd') ∧
    MarkSplit A Q (ss2 rd') (ss3 rd') ∧ (ss2 rd').L = [.reset 0x100 0x10000000] ∧
    MarkResults isUnshared markMtRc 0x100 (Vr cs) rd (.ret Vs1 rd') := by
  obtain ⟨rd, hV⟩ := wfS
  obtain ⟨rd', hw⟩ := markWrites_exists (Vr cs) rd markMtRc (M := [0x100]) (by decide)
  have hV' : Vs1.WF A rd' := hV.markWrites (by simp [LeanHeap.Live, os_at])
    (fun c hc o ho => by
      simp only [List.mem_singleton] at hc; subst hc; rw [os_at] at ho; cases ho; unfold RcRange; decide) hw
  -- the thread parks its one reference: nothing reaches the object through another
  have hpriv : ∀ x, ¬ (ss1 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.allParked, ss1, ss0, rs0] at h
    · have h1 := mem_of_lookup (l := lr cs) ho
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1; exact absurd h0 (by decide)
  have h01 : MarkSplit A Q (ss0 rd) (ss1 rd) :=
    .start (parked := hs) os_at (by decide) (show 0 < hs 0x100 by decide) (markSetR (by decide)) preS
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt os_at) rfl
  have hst : MarkStep isUnshared markMtRc (rs0.walk (ss1 rd).V.heap) ts1 :=
    .mark (x := 0x100) (rest := []) (o := os) rfl (by decide) os_at (by decide)
  have h12 : MarkSplit A Q (ss1 rd) (ss2 rd') :=
    .step (i := 0) rfl rfl rfl hst (fun _ => ⟨List.not_mem_nil, hV.countWordAt os_at⟩)
      (fun y hy => by
        simp only [ts1, rs0, os, ObjBody.markPushList, ObjBody.fields, List.foldl_nil,
          List.nil_append, List.length_nil, List.drop_zero, List.mem_singleton] at hy
        subst hy
        exact ⟨List.mem_singleton_self _, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      (supportR cs) hw rfl rfl rfl rfl rfl rfl rfl rfl
  have h23 : MarkSplit A Q (ss2 rd') (ss3 rd') :=
    .finish (i := 0) rfl rfl rfl
      (fun m hm => by
        simp only [rs1, ts1, rs0, os, ObjBody.markPushList, ObjBody.fields, List.foldl_nil,
          List.nil_append, List.mem_singleton] at hm
        subst hm
        have ho : Vs1.heap 0x100 = some (⟨markMtRc cs, 8, 0, 0⟩, .ctor [] []) := by decide
        exact ⟨_, ho, hV'.1.objAt ho, fun _ => rfl, fun b hb => by
          simp [ObjBody.refs, ObjBody.fields] at hb⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x h => h.elim (fun h => absurd h (GState.not_reserved_nil rfl x))
        fun h => absurd h (GState.not_marked_nil rfl x)) (by decide) rfl
  have hret := MarkSplit.realize_ret (i := 0) (r' := rs1) hV.1 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (.step h12 rfl one_other (.refl _)) rfl rfl rfl
  exact ⟨rd, rd', h01, h12, h23,
    show [] ++ _ = _ from (List.nil_append _).trans
      (markResetLedger_single (o := os) os_at (by decide) (by decide) (by decide)), hret⟩

/-! ## A pause between a parent and its child -/

/-- A one-record state whose record's worklist is not empty: no split
step erases the record (only `finish` erases one, at an empty worklist). -/
theorem keeps_record {s : GState} {r : Marking} (hm : s.marks = [r]) (he : r.todo ≠ []) :
    ∀ s', MarkSplit A Q s s' → s'.marks ≠ [] := fun s' h => by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk]; simp
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk, hm]; cases ‹Nat› <;> simp
  | fail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk, hm]; cases ‹Nat› <;> simp
  | @finish j r' hi _ ht _ _ _ _ _ _ _ _ _ =>
    rw [hm] at hi
    cases j with
    | zero => cases hi; exact absurd ht he
    | succ => cases hi

def op : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x200, 0x300] [])

/-- The marking thread's references: the one to `R` (the other thread holds `S`). -/
def hp : Nat → Nat := heldOf [(0x100, 1)]

def rp0 : Marking := ⟨0x100, [0x100, 0x200], [0x100], markWorklistInline, [], [], false, hp, false, none⟩

/-- The walk after the iteration that marks the parent `R`: `C` and `S`
pushed, `C`'s count not yet written. -/
def tp1 : MarkWalk := op.2.markPushList.foldl MarkWalk.push
  ⟨V.heap.setRc 0x100 (markMtRc op.1.rc), [], rp0.cap, rp0.reqs, rp0.done ++ [0x100]⟩

def rp1 : Marking := { rp0 with todo := tp1.todo, cap := tp1.cap, reqs := tp1.reqs, done := tp1.done }

def sp0 (rd : ByteReader) : GState := ⟨V, rd, heldOf hl, [], [], [], [], [], [], []⟩

def sp1 (rd : ByteReader) : GState := { sp0 rd with marks := [rp0] }

def Vp1 : AllocView := { V with heap := V.heap.markRc [0x100] markMtRc }

def sp2 (rd' : ByteReader) : GState :=
  ⟨Vp1, rd', heldOf hl, [] ++ markResetLedger V.heap [0x100, 0x200, 0x300] (heldOf hl) [] [0x100],
    [], [], [], [], [rp1], []⟩

theorem op_at : V.heap 0x100 = some op := rfl

/-- The start and the iteration that marks `R`, from laid-out bytes. -/
theorem pause_steps : ∃ rd, V.WF A rd ∧ MarkSplit A Q (sp0 rd) (sp1 rd) ∧
    ∃ rd', MarkWrites [0x100] markMtRc V rd Vp1 rd' ∧ MarkSplit A Q (sp1 rd) (sp2 rd') := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨rd', hw⟩ := markWrites_exists V rd markMtRc (M := [0x100]) (by decide)
  have hS : Support V.heap [0x100, 0x200, 0x300] := ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩
  -- parked, `R` and `C` are reached through no reference in use: the other
  -- thread's `S` has no slot
  have hroots : ∀ r, ((sp1 rd).allParked r < (sp1 rd).held r ∨
      (∃ o, (sp1 rd).V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ (sp1 rd).D) → r = 0x300 := by
    intro r hr
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp only [GState.allParked, sp1, sp0, rp0, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, hp, heldOf, hl, List.lookup] at h
      by_cases e1 : r = 0x100
      · subst e1; simp at h
      by_cases e3 : r = 0x300
      · exact e3
      simp [beq_false_of_ne e1, beq_false_of_ne e3] at h
    · have h1 := mem_of_heap ho
      simp only [l, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide)
  have hpriv : ∀ x ∈ [0x100, 0x200], ¬ (sp1 rd).UnparkedReach x := fun x hx h => by
    have := reach_sub (S := (· = 0x300)) hroots (fun y o z hy ho hlt => by
      subst hy
      change V.heap 0x300 = some o at ho
      rw [show V.heap 0x300 = some (⟨-2, 8, 0, 0⟩, .ctor [] []) from rfl] at ho
      cases ho; simp [ObjBody.refs, ObjBody.fields] at hlt) h
    subst this; simp at hx
  have h01 : MarkSplit A Q (sp0 rd) (sp1 rd) :=
    .start (parked := hp) op_at (by decide) (show 0 < hp 0x100 by decide) markSetMt pre
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x hx,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt op_at) rfl
  have hst : MarkStep isUnshared markMtRc (rp0.walk (sp1 rd).V.heap) tp1 :=
    .mark (x := 0x100) (rest := []) (o := op) rfl (by decide) op_at (by decide)
  have h12 : MarkSplit A Q (sp1 rd) (sp2 rd') :=
    .step (i := 0) rfl rfl rfl hst (fun _ => ⟨List.not_mem_nil, hV.countWordAt op_at⟩)
      (fun y hy => by
        have : tp1.done.drop rp0.done.length = [0x100] := by decide
        rw [this, List.mem_singleton] at hy
        subst hy
        exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      hS hw rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨rd, hV, h01, rd', hw, h12⟩

/-- **A pause between a parent and its child**: the start and the
iteration that marks `R` are split steps; after it `R`'s count reads
shared (`-1`) and `C`'s is still `1`, `R` is marked and `C` reserved,
not marked; and no split step erases the record before the walk ends
(`resume` takes the walk on to its finish, with `GState.Sees` and the
publication rule on `R` before and after). -/
theorem pause : ∃ rd rd', MarkSplit A Q (sp0 rd) (sp1 rd) ∧ MarkSplit A Q (sp1 rd) (sp2 rd') ∧
    (Vp1.heap 0x100).map (·.1.rc) = some (-1) ∧ (Vp1.heap 0x200).map (·.1.rc) = some 1 ∧
    (sp2 rd').Marked 0x100 ∧ ¬ (sp2 rd').Marked 0x200 ∧ (sp2 rd').Reserved 0x200 ∧
    0x200 ∈ rp1.todo ∧ ∀ s', MarkSplit A Q (sp2 rd') s' → s'.marks ≠ [] := by
  obtain ⟨rd, hV, h01, rd', hw, h12⟩ := pause_steps
  have hd : rp1.done = [0x100] := by decide
  have hmk : (sp2 rd').Marked 0x100 := ⟨rp1, List.mem_singleton_self _, by rw [hd]; simp⟩
  have hrc : Vp1.heap 0x100 = some (⟨-1, 24, 2, 0⟩, op.2) := by decide
  refine ⟨rd, rd', h01, h12, by decide, by decide, hmk, ?_, ⟨rp1, List.mem_singleton_self _, by decide⟩,
    by decide, keeps_record rfl (by decide)⟩
  rintro ⟨r, hr, hx⟩
  simp only [sp2, List.mem_singleton] at hr
  subst hr; rw [hd] at hx; simp at hx

/-- The paused state as a call's: the call holds nothing. -/
def rsp (rd' : ByteReader) : RunState := ⟨sp2 rd', fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- **The parked reference is no other thread's to drop**: a step of
another thread consuming the marking thread's reference to `R` is no
`OtherStep` (`notCall`, the parked references beside the threads'; the
marking has not failed, so no cleanup spends it). -/
theorem parked_drop_rejected (rd' : ByteReader) {p : Nat → Nat} {s' : RunState} :
    ¬ OtherStep A [] Q (fun _ => 0) (single 0x100) p (rsp rd') s' := by
  intro h
  have h1 := h.notCall 0x100
  have e : (rsp rd').g.markHeld 0x100 = 1 := by
    simp [rsp, sp2, rp1, rp0, GState.markHeld, Marking.foreign, hp, heldOf, List.lookup]
  have e' : (rsp rd').g.held 0x100 = 1 := by simp [rsp, sp2, heldOf, hl, List.lookup]
  rw [single_self] at h1
  rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨-, hc0⟩ | hc
  · rw [GState.markHeld_unmark hmk] at h1; omega
  · have := congrFun hc0 0x100; rw [single_self] at this; cases this
  · obtain ⟨r, hr, hf⟩ := hc.failed
    simp only [rsp, sp2, List.mem_singleton] at hr
    subst hr; exact absurd hf (by decide)

/-- **The paused child is private**: `C`, reserved and not yet marked, is
reached through no reference the other threads use (`OtherAccessible`),
so no other thread's step changes it, acquires it or stores it
(`OtherStep.access`, `OtherStep.stores`). -/
theorem paused_private (rd' : ByteReader) : ¬ OtherAccessible (fun _ => 0) (rsp rd') 0x200 := by
  intro h
  have := reach_sub (S := (· = 0x300)) (fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp only [rsp, GState.parkedHeld, GState.pendHeld, GState.markHeld, Marking.foreign, sp2, rp1, rp0, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, Nat.zero_add, hp, heldOf, hl, List.lookup] at h
      by_cases e1 : r = 0x100
      · subst e1; simp at h
      by_cases e3 : r = 0x300
      · exact e3
      simp [beq_false_of_ne e1, beq_false_of_ne e3] at h
    · change Vp1.heap r = some o at ho
      simp only [Vp1, LeanHeap.markRc] at ho
      split at ho
      · next hr =>
        simp only [List.mem_singleton] at hr; subst hr
        rw [op_at] at ho; cases ho; exact absurd h0 (by decide)
      · have h1 := mem_of_heap ho
        simp only [l, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
        rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide))
    (fun y o z hy ho hlt => by
      subst hy
      change Vp1.heap 0x300 = some o at ho
      rw [show Vp1.heap 0x300 = some (⟨-2, 8, 0, 0⟩, .ctor [] []) from rfl] at ho
      cases ho; simp [ObjBody.refs, ObjBody.fields] at hlt) h
  cases this

/-! ## The pause resumed: the walk finishes and publishes `R` -/

theorem support_markRc {H : LeanHeap} {S M : List Nat} {f : Int → Int} (h : Support H S) :
    Support (H.markRc M f) S :=
  ⟨h.1, fun a ha => h.2 a (by
    cases e : H a with
    | none => rw [← LeanHeap.markRc_none (M := M) (f := f)] at e; rw [e] at ha; cases ha
    | some => rfl)⟩

/-- The paused ledger is empty: marking `R` at count 1 resets nothing. -/
theorem L2_nil {rd' : ByteReader} : (sp2 rd').L = [] := by
  show [] ++ markResetLedger V.heap [0x100, 0x200, 0x300] (heldOf hl) [] [0x100] = []
  rw [markResetLedger_eq_nil fun c hc o ho => by
    simp only [List.mem_singleton] at hc; subst hc; rw [op_at] at ho; cases ho; decide]
  rfl

/-- The walk after `S`, shared, is popped and skipped. -/
def tp2 : MarkWalk := ⟨Vp1.heap, [0x200], tp1.cap, tp1.reqs, tp1.done⟩

def rp2 : Marking := { rp1 with todo := tp2.todo, cap := tp2.cap, reqs := tp2.reqs, done := tp2.done }

def Vp2 : AllocView := { Vp1 with heap := Vp1.heap.markRc [] markMtRc }

def sp3 (rd : ByteReader) : GState := ⟨Vp2, rd, heldOf hl, [], [], [], [], [], [rp2], []⟩

/-- The walk after `C` is popped and marked: the worklist empty. -/
def tp3 : MarkWalk := ⟨Vp2.heap.setRc 0x200 (markMtRc 1), [], tp2.cap, tp2.reqs, tp2.done ++ [0x200]⟩

def rp3 : Marking := { rp2 with todo := tp3.todo, cap := tp3.cap, reqs := tp3.reqs, done := tp3.done }

def Vp3 : AllocView := { Vp2 with heap := Vp2.heap.markRc [0x200] markMtRc }

def sp4 (rd : ByteReader) : GState := ⟨Vp3, rd, heldOf hl, [], [], [], [], [], [rp3], []⟩

/-- The finished state: the record gone. -/
def sp5 (rd : ByteReader) : GState := { sp4 rd with marks := [] }

/-- **The pause resumed, and the real rules on `R`**: from the paused
state the walk skips `S`, marks `C` and finishes, publishing `R` and `C`.
While paused, `R` (shared by count) is not what the empty references see
(`GState.Sees`: no marked object is a shared root, and nothing reaches
`R` from `S`), and no `EnvStep` gains a slot to `R` in a shared object
(`EnvStep.shares`, from `EnvStepP.write`'s and the other sharing kinds'
premises). Once finished, `R` is a shared root of `GState.Sees`. -/
theorem resume : ∃ rd rd' rd₂ rd₃, MarkSplit A Q (sp0 rd) (sp1 rd) ∧
    MarkSplit A Q (sp1 rd) (sp2 rd') ∧ MarkSplit A Q (sp2 rd') (sp3 rd₂) ∧
    MarkSplit A Q (sp3 rd₂) (sp4 rd₃) ∧ MarkSplit A Q (sp4 rd₃) (sp5 rd₃) ∧
    ¬ (sp2 rd').Sees (fun _ => 0) 0x100 ∧
    (∀ (hf c p : Nat → Nat) (s' : GState), EnvStep A [] Q hf c p (sp2 rd') s' →
      ∀ x o o', (sp2 rd').V.heap x = some o → s'.V.heap x = some o' →
        o.2.refs.count 0x100 < o'.2.refs.count 0x100 → isUnshared o.1.rc = false → False) ∧
    (sp5 rd₃).Sees (fun _ => 0) 0x100 := by
  obtain ⟨rd, hV, h01, rd', hw, h12⟩ := pause_steps
  have hrc : Vp1.heap 0x100 = some (⟨-1, 24, 2, 0⟩, op.2) := by decide
  have hV1 : Vp1.WF A rd' := hV.markWrites (by simp [LeanHeap.Live, op_at])
    (fun c hc o ho => by
      simp only [List.mem_singleton] at hc; subst hc; rw [op_at] at ho; cases ho; unfold RcRange; decide) hw
  obtain ⟨rd₂, hw₂⟩ := markWrites_exists Vp1 rd' markMtRc (M := []) (by decide)
  have hV2 : Vp2.WF A rd₂ := hV1.markWrites (fun _ h => by cases h) (fun _ h => by cases h) hw₂
  obtain ⟨rd₃, hw₃⟩ := markWrites_exists Vp2 rd₂ markMtRc (M := [0x200]) (by decide)
  have hC : Vp2.heap 0x200 = some (⟨1, 8, 0, 0⟩, .ctor [] []) := by decide
  have hV3 : Vp3.WF A rd₃ := hV2.markWrites (by simp [LeanHeap.Live, hC])
    (fun c hc o ho => by
      simp only [List.mem_singleton] at hc; subst hc; rw [hC] at ho; cases ho; unfold RcRange; decide) hw₃
  have hS : Support V.heap [0x100, 0x200, 0x300] := ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩
  have h23 : MarkSplit A Q (sp2 rd') (sp3 rd₂) :=
    .step (i := 0) (x := 0x300) (rest := [0x200]) (t := tp2) (S := [0x100, 0x200, 0x300])
      rfl rfl (by decide)
      (.skip (x := 0x300) (rest := [0x200]) rfl
        (.inr ⟨(⟨-2, 8, 0, 0⟩, .ctor [] []), by show Vp1.heap 0x300 = _; decide, by decide⟩))
      (fun _ => ⟨List.not_mem_nil, hV1.countWordAt (by decide : Vp1.heap 0x300 = some (⟨-2, 8, 0, 0⟩, .ctor [] []))⟩)
      (fun y hy => by
        have : tp2.done.drop rp1.done.length = [] := by decide
        change y ∈ tp2.done.drop rp1.done.length at hy
        rw [this] at hy; cases hy)
      (support_markRc hS) hw₂ rfl
      (by rw [L2_nil]; rfl) rfl rfl rfl rfl rfl rfl
  have h34 : MarkSplit A Q (sp3 rd₂) (sp4 rd₃) :=
    .step (i := 0) (x := 0x200) (rest := []) (t := tp3) (S := [0x100, 0x200, 0x300]) rfl rfl rfl
      (.mark (o := (⟨1, 8, 0, 0⟩, .ctor [] [])) rfl (by decide) hC (by decide))
      (fun _ => ⟨List.not_mem_nil, hV2.countWordAt hC⟩)
      (fun y hy => by
        have : tp3.done.drop rp2.done.length = [0x200] := by decide
        change y ∈ tp3.done.drop rp2.done.length at hy
        rw [this, List.mem_singleton] at hy
        subst hy
        exact ⟨by decide, id, fun o ho => ⟨hV2.1.objAt ho, fun _ => rfl⟩⟩)
      (show Support (Vp1.heap.markRc [] markMtRc) _ from
        support_markRc (M := []) (f := markMtRc) (support_markRc (M := [0x100]) (f := markMtRc) hS)) hw₃ rfl
      (by
        show [] = [] ++ markResetLedger Vp2.heap [0x100, 0x200, 0x300] (heldOf hl) []
          (tp3.done.drop rp2.done.length)
        rw [show tp3.done.drop rp2.done.length = [0x200] by decide, markResetLedger_eq_nil
          fun c hc o ho => by
            simp only [List.mem_singleton] at hc; subst hc; rw [hC] at ho; cases ho; decide]
        rfl)
      rfl rfl rfl rfl rfl rfl
  have hR3 : Vp3.heap 0x100 = some (⟨-1, 24, 2, 0⟩, op.2) := by decide
  have hC3 : Vp3.heap 0x200 = some (⟨-1, 8, 0, 0⟩, .ctor [] []) := by decide
  have hS3 : Vp3.heap 0x300 = some (⟨-2, 8, 0, 0⟩, .ctor [] []) := by decide
  have h45 : MarkSplit A Q (sp4 rd₃) (sp5 rd₃) :=
    .finish (i := 0) rfl rfl rfl
      (fun m hm => by
        have hd : rp3.done = [0x100, 0x200] := by decide
        rw [hd] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · refine ⟨_, hR3, hV3.1.objAt hR3, fun _ => rfl, fun b hb => ?_⟩
          rw [show op.2.refs = [0x200, 0x300] by decide] at hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact .inl (by rw [hd]; decide)
          · refine .inr ⟨⟨_, hS3, by decide⟩, List.not_mem_nil, ?_⟩
            rintro ⟨r, hr, hx⟩
            simp only [sp4, List.mem_singleton] at hr
            subst hr; rw [hd] at hx; simp at hx
        · exact ⟨_, hC3, hV3.1.objAt hC3, fun _ => rfl, fun b hb => by
            simp [ObjBody.refs, ObjBody.fields] at hb⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x h => h.elim (fun h => absurd h (GState.not_reserved_nil rfl x))
        fun h => absurd h (GState.not_marked_nil rfl x)) (by decide) rfl
  have hmk : (sp2 rd').Marked 0x100 := ⟨rp1, List.mem_singleton_self _, by decide⟩
  refine ⟨rd, rd', rd₂, rd₃, h01, h12, h23, h34, h45, fun h => ?_, fun hf c p s' he x o o' ho ho' hlt hx => ?_,
    .root (.inr ⟨⟨_, hR3, by decide, .inr fun ⟨r, hr, _⟩ => by cases hr⟩, List.not_mem_nil⟩)⟩
  · -- the roots are `S` alone, which has no slot
    have := reach_sub (S := (· = 0x300)) (fun r hr => by
      rcases hr with h | ⟨⟨o, ho, hu, h0⟩, -⟩
      · exact absurd h (Nat.lt_irrefl 0)
      · change Vp1.heap r = some o at ho
        by_cases e1 : r = 0x100
        · subst e1; rw [hrc] at ho; cases ho
          rcases h0 with h0 | h0
          · cases h0
          · exact absurd hmk h0
        rw [show Vp1.heap r = V.heap r from
          LeanHeap.markRc_of_not_mem (by simpa using e1)] at ho
        have h1 := mem_of_heap ho
        simp only [l, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · exact absurd rfl e1
        · exact absurd hu (by decide)
        · rfl)
      (fun y o z hy ho hlt => by
        subst hy
        change Vp1.heap 0x300 = some o at ho
        rw [show Vp1.heap 0x300 = some (⟨-2, 8, 0, 0⟩, .ctor [] []) from rfl] at ho
        cases ho; simp [ObjBody.refs, ObjBody.fields] at hlt) h
    cases this
  · obtain ⟨-, -, -, -, -, -, -, hgain, -⟩ := he.shares
    obtain ⟨_, _, _, hn, -⟩ := hgain x o o' 0x100 ho ho' hlt hx
    exact hn hmk

/-! ## A caught failure -/

/-- A one-record state whose record failed: no split step changes the
record (each iteration and the finish ask for a record not failed). -/
theorem failed_kept {s : GState} {r : Marking} (hm : s.marks = [r]) (hf : r.failed = true) :
    ∀ s', MarkSplit A Q s s' → s'.marks[0]? = some r := fun s' h => by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk, hm]; rfl
  | @step j r' _ _ _ _ hi hfl =>
    rw [hm] at hi
    cases j with
    | zero => cases hi; rw [hf] at hfl; cases hfl
    | succ => cases hi
  | @fail j r' _ _ _ _ _ hi hfl =>
    rw [hm] at hi
    cases j with
    | zero => cases hi; rw [hf] at hfl; cases hfl
    | succ => cases hi
  | @finish j r' hi hfl =>
    rw [hm] at hi
    cases j with
    | zero => cases hi; rw [hf] at hfl; cases hfl
    | succ => cases hi

def ow : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 17 (List.replicate 17 0x400))

def Mw : List Nat := markClosure isUnshared W.heap 3 (markStart isUnshared W.heap 0x100)

def hw : Nat → Nat := heldOf [(0x100, 1)]

def rw0 : Marking := ⟨0x100, Mw, [0x100], markWorklistInline, [], [], false, hw, false, none⟩

/-- The walk after the iteration that marks the array: its 17th push
makes the first growth request. -/
def tw1 : MarkWalk := ow.2.markPushList.foldl MarkWalk.push
  ⟨W.heap.setRc 0x100 (markMtRc ow.1.rc), [], rw0.cap, rw0.reqs, rw0.done ++ [0x100]⟩

/-- The record `MarkSplit.fail` leaves at the iteration's first request:
failed, its worklist freed, the requests up to the failing one. -/
def rw1 : Marking :=
  { rw0 with todo := [], cap := 0, reqs := tw1.reqs.take 1, done := tw1.done, failed := true }

def sw0 (rd : ByteReader) : GState := ⟨W, rd, hw, [], [], [], [], [], [], []⟩

def sw1 (rd : ByteReader) : GState := { sw0 rd with marks := [rw0] }

def Ww1 : AllocView := { W with heap := W.heap.markRc [0x100] markMtRc }

def sw2 (rd' : ByteReader) : GState :=
  ⟨Ww1, rd', hw, [] ++ markResetLedger W.heap [0x100, 0x400] hw [] [0x100], [], [], [], [], [rw1], []⟩

theorem ow_at : W.heap 0x100 = some ow := rfl

/-- **A caught failure, split**: the start and the iteration whose
pushes make the first growth request (`MarkSplit.fail`) are split steps;
the record is kept, failed, the array marked and the child reserved and
not marked, and no `EnvStep` gains a slot to the array in a shared
object (`EnvStep.shares`); no split step changes the record;
and the run realizes `MarkResults`' `failed` state, the state a caller
catching `std::bad_alloc` sees. -/
theorem caught : ∃ rd rd', MarkSplit A Q (sw0 rd) (sw1 rd) ∧ MarkSplit A Q (sw1 rd) (sw2 rd') ∧
    (sw2 rd').Marked 0x100 ∧ (sw2 rd').Reserved 0x400 ∧ ¬ (sw2 rd').Marked 0x400 ∧
    (∀ (hf c p : Nat → Nat) (s' : GState), EnvStep A [] Q hf c p (sw2 rd') s' →
      ∀ x o o', (sw2 rd').V.heap x = some o → s'.V.heap x = some o' →
        o.2.refs.count 0x100 < o'.2.refs.count 0x100 → isUnshared o.1.rc = false → False) ∧
    (∀ s', MarkSplit A Q (sw2 rd') s' → s'.marks[0]? = some rw1) ∧
    MarkResults isUnshared markMtRc 0x100 W rd (.failed 1 Ww1 rd') := by
  obtain ⟨rd, hV⟩ := wfW
  obtain ⟨rd', hwr⟩ := markWrites_exists W rd markMtRc (M := [0x100]) (by decide)
  have hS : Support W.heap [0x100, 0x400] := ⟨by decide, fun a ha => lookup_isSome_mem (l := lw) ha⟩
  -- the thread parks its one reference: nothing reaches the array or its child through another
  have hpriv : ∀ x, ¬ (sw1 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.allParked, sw1, sw0, rw0] at h
    · have h1 := mem_of_lookup (l := lw) ho
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide)
  have h01 : MarkSplit A Q (sw0 rd) (sw1 rd) :=
    .start (parked := hw) ow_at (by decide) (show 0 < hw 0x100 by decide) markSetW preW
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt ow_at) rfl
  have hst : MarkStep isUnshared markMtRc (rw0.walk (sw1 rd).V.heap) tw1 :=
    .mark (x := 0x100) (rest := []) (o := ow) rfl (by decide) ow_at (by decide)
  have h12 : MarkSplit A Q (sw1 rd) (sw2 rd') :=
    .fail (i := 0) (k := 1) rfl rfl rfl hst ⟨by decide, by decide⟩ (fun _ => ⟨List.not_mem_nil, hV.countWordAt ow_at⟩)
      (fun y hy => by
        have : tw1.done.drop rw0.done.length = [0x100] := by decide
        rw [this, List.mem_singleton] at hy
        subst hy
        exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      hS hwr rfl rfl rfl rfl rfl rfl rfl rfl
  have hd : rw1.done = [0x100] := by decide
  have hmk : (sw2 rd').Marked 0x100 := ⟨rw1, List.mem_singleton_self _, by rw [hd]; simp⟩
  have hk := MarkSplit.realize_failed (i := 0) (r' := rw1) hV.1 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (.step h12 rfl one_other (.refl _)) rfl rfl
  refine ⟨rd, rd', h01, h12, hmk, ⟨rw1, List.mem_singleton_self _, by decide⟩, ?_,
    fun _ _ _ _ he x o o' ho ho' hlt hx => by
      obtain ⟨-, -, -, -, -, -, -, hgain, -⟩ := he.shares
      obtain ⟨_, _, _, hn, -⟩ := hgain x o o' 0x100 ho ho' hlt hx
      exact hn hmk, failed_kept rfl rfl, hk⟩
  rintro ⟨r, hr, hx⟩
  simp only [sw2, List.mem_singleton] at hr
  subst hr; rw [hd] at hx; simp at hx

/-! ## Two requests in one iteration, the first failing

An array of 33 references to one child: the iteration that marks it
pushes 33 words, the 17th into a full inline worklist (a request of 256
bytes) and the 33rd into a full one of 32 slots (512 bytes). Either may
fail; the record names the failing one as its last, and the run alone
realizes `MarkResults`' `failed` state at that request, the first here
(`k = 1`), with the second never made. -/

def lw₂ : List (Nat × Obj) :=
  [(0x100, (⟨1, 0, 0, Layout.tagArray⟩, .array 33 (List.replicate 33 0x400))),
    (0x400, (⟨33, 8, 0, 0⟩, .ctor [] []))]

def W₂ : AllocView := .ofHeap (.ofList lw₂)

theorem wfW₂ : ∃ rd, W₂.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lw₂) (by decide) (by decide)
  exact ⟨rd, h, List.nodup_nil, by simp [W₂, AllocView.ofHeap], by simp [W₂, AllocView.ofHeap],
    by simp [W₂, AllocView.ofHeap], hW⟩

def ow₂ : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 33 (List.replicate 33 0x400))

theorem ow₂_at : W₂.heap 0x100 = some ow₂ := rfl

def Mw₂ : List Nat := markClosure isUnshared W₂.heap 3 (markStart isUnshared W₂.heap 0x100)

theorem markSetW₂ : MarkSet isUnshared W₂.heap 0x100 Mw₂ := markSet_of_check (by decide)

theorem preW₂ : MarkMtPre 0x100 W₂ := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := lw₂) ho
  simp only [lw₂, List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

def rv0 : Marking := ⟨0x100, Mw₂, [0x100], markWorklistInline, [], [], false, hw, false, none⟩

/-- The walk after the iteration that marks the array, had both requests
been met. -/
def tv1 : MarkWalk := ow₂.2.markPushList.foldl MarkWalk.push
  ⟨W₂.heap.setRc 0x100 (markMtRc ow₂.1.rc), [], rv0.cap, rv0.reqs, rv0.done ++ [0x100]⟩

/-- The iteration makes two requests, 256 and 512 bytes. -/
theorem tv1_reqs : tv1.reqs = [256, 512] := by decide

/-- The record a failure at the first request leaves: only that request. -/
def rv1 : Marking :=
  { rv0 with todo := [], cap := 0, reqs := tv1.reqs.take 1, done := tv1.done, failed := true }

def sv0 (rd : ByteReader) : GState := ⟨W₂, rd, hw, [], [], [], [], [], [], []⟩

def sv1 (rd : ByteReader) : GState := { sv0 rd with marks := [rv0] }

def Wv1 : AllocView := { W₂ with heap := W₂.heap.markRc [0x100] markMtRc }

def sv2 (rd' : ByteReader) : GState :=
  ⟨Wv1, rd', hw, [] ++ markResetLedger W₂.heap [0x100, 0x400] hw [] [0x100], [], [], [], [], [rv1], []⟩

theorem rv1_reqs : rv1.reqs = [256] := by decide
theorem hstv {rd : ByteReader} : MarkStep isUnshared markMtRc (rv0.walk (sv1 rd).V.heap) tv1 :=
    .mark (x := 0x100) (rest := []) (o := ow₂) rfl (by decide) ow₂_at (by decide)
theorem tv1_drop : tv1.done.drop rv0.done.length = [0x100] := by decide
theorem startv {rd : ByteReader} (hV : W₂.WF A rd) : MarkSplit A Q (sv0 rd) (sv1 rd) := by
  have hpriv : ∀ x, ¬ (sv1 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.allParked, sv1, sv0, rv0] at h
    · have h1 := mem_of_lookup (l := lw₂) ho
      simp only [lw₂, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide)
  exact .start (parked := hw) ow₂_at (by decide) (show 0 < hw 0x100 by decide) markSetW₂ preW₂
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt ow₂_at) rfl
theorem failv₁ {rd rd' : ByteReader} (hV : W₂.WF A rd)
    (hwr : MarkWrites [0x100] markMtRc W₂ rd Wv1 rd') : MarkSplit A Q (sv1 rd) (sv2 rd') := by
  have hS : Support W₂.heap [0x100, 0x400] := ⟨by decide, fun a ha => lookup_isSome_mem (l := lw₂) ha⟩
  have hy : ∀ y ∈ tv1.done.drop rv0.done.length, y ∈ rv0.res ∧ ¬ Q y ∧ ∀ o, (sv1 rd).V.heap y = some o →
      ObjAt A (sv1 rd).rd y o ∧ ∀ z, (sv1 rd).L.count (.stale y z) = 0 := fun y hy => by
    rw [tv1_drop, List.mem_singleton] at hy
    subst hy
    exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩
  exact .fail (i := 0) (k := 1) rfl rfl rfl hstv ⟨by decide, by decide⟩
      (fun _ => ⟨List.not_mem_nil, hV.countWordAt ow₂_at⟩) hy hS hwr rfl rfl rfl rfl rfl rfl rfl rfl
theorem realizev {rd rd' : ByteReader} (hV : W₂.WF A rd)
    (hwr : MarkWrites [0x100] markMtRc W₂ rd Wv1 rd') :
    MarkResults isUnshared markMtRc 0x100 W₂ rd (.failed 1 Wv1 rd') :=
  MarkSplit.realize_failed (i := 0) (r' := rv1) hV.1 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (.step (failv₁ hV hwr) rfl one_other (.refl _)) rfl rfl
/-- The record a failure at the second request leaves: both requests. -/
def rv2 : Marking :=
  { rv0 with todo := [], cap := 0, reqs := tv1.reqs.take 2, done := tv1.done, failed := true }

def sv3 (rd' : ByteReader) : GState :=
  ⟨Wv1, rd', hw, [] ++ markResetLedger W₂.heap [0x100, 0x400] hw [] [0x100], [], [], [], [], [rv2], []⟩

theorem failv₂ {rd rd' : ByteReader} (hV : W₂.WF A rd)
    (hwr : MarkWrites [0x100] markMtRc W₂ rd Wv1 rd') : MarkSplit A Q (sv1 rd) (sv3 rd') := by
  have hS : Support W₂.heap [0x100, 0x400] := ⟨by decide, fun a ha => lookup_isSome_mem (l := lw₂) ha⟩
  have hy : ∀ y ∈ tv1.done.drop rv0.done.length, y ∈ rv0.res ∧ ¬ Q y ∧ ∀ o, (sv1 rd).V.heap y = some o →
      ObjAt A (sv1 rd).rd y o ∧ ∀ z, (sv1 rd).L.count (.stale y z) = 0 := fun y hy => by
    rw [tv1_drop, List.mem_singleton] at hy
    subst hy
    exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩
  exact .fail (i := 0) (k := 2) rfl rfl rfl hstv ⟨by decide, by decide⟩
      (fun _ => ⟨List.not_mem_nil, hV.countWordAt ow₂_at⟩) hy hS hwr rfl rfl rfl rfl rfl rfl rfl rfl

theorem rv2_reqs : rv2.reqs = [256, 512] := by decide
/-- **The first of two requests in one iteration fails**: the failed
record names one request (`[256]`, not the 512 bytes never asked for),
and the run alone realizes `MarkResults`' failure at request 1. A
failure at the second is another step, its record naming both. -/
theorem caught_first : ∃ rd rd', MarkSplit A Q (sv0 rd) (sv1 rd) ∧ MarkSplit A Q (sv1 rd) (sv2 rd') ∧
    rv1.reqs = [256] ∧ MarkResults isUnshared markMtRc 0x100 W₂ rd (.failed 1 Wv1 rd') ∧
    MarkSplit A Q (sv1 rd) (sv3 rd') ∧ rv2.reqs = [256, 512] := by
  obtain ⟨rd, hV⟩ := wfW₂
  obtain ⟨rd', hwr⟩ := markWrites_exists W₂ rd markMtRc (M := [0x100]) (by decide)
  exact ⟨rd, rd', startv hV, failv₁ hV hwr, rv1_reqs, realizev hV hwr, failv₂ hV hwr, rv2_reqs⟩

/-! ## A failed marking's cleanup

The caught state's failed record parks the thread's one reference to
the array, which it marked, and reserves the array and its child. While
the reference is parked no cleanup releases the array or erases the
record: a release asks for an object its parked references do not
reach, and an erase for nothing parked. Only spending the reference
takes the array off: a drop that frees nothing keeps it reserved, and a
deletion's start puts it on the deletion list.

The rest tests the release and erase rules alone, from a state that is
not one of the discipline: the caught record with nothing parked but the
spent reference still counted (`sz`; in the runtime the one reference's
drop is `spendDel`, which releases both objects at once). There both
objects may be released, each a step of another thread
(`MarkCleanup.otherStep`); the array stays marked after its release
(its mark is removed only when it enters the deletion list), so the
record, its mark kept, is not erased. A release after a spend that
frees nothing, from a state of the discipline, has no fixture. -/

theorem Mw_eq : Mw = [0x100, 0x400] := by decide

/-- **The parked root stays reserved or enters the deletion list.** -/
theorem cleanup_keeps_root (rd' : ByteReader) {c : Nat → Nat} {s' : GState}
    (h : MarkCleanup A c (sw2 rd') s') : s'.Reserved 0x100 ∨ 0x100 ∈ s'.D := by
  have hone : ∀ {i : Nat} {r : Marking}, (sw2 rd').marks[i]? = some r → r = rw1 := fun hi => by
    have := List.mem_of_getElem? hi
    simpa [sw2] using this
  cases h with
  | @spendLive _ _ i a r hi _ _ _ _ hm =>
    cases hone hi
    exact .inl ⟨rw1.spend a, by rw [hm]; exact Marking.mem_set_self hi,
      show 0x100 ∈ rw1.res by simp [rw1, rw0, Mw_eq]⟩
  | @spendDel _ _ i a r hi _ ha hd _ _ _ _ =>
    cases hone hi
    have e : a = 0x100 := Classical.byContradiction fun e => by
      simp [rw1, rw0, hw, heldOf, List.lookup, show (a == 256) = false from beq_eq_false_iff_ne.mpr e] at ha
    subst e
    right; rw [(hd.consuming (single_self _)).2.2]; exact List.mem_cons.mpr (.inl rfl)
  | @release _ _ i x r hi _ hx hnp e =>
    cases hone hi
    subst e
    by_cases ex : x = 0x100
    · subst ex
      exact absurd (.root (by simp [GState.allParked, sw2, rw1, rw0, hw, heldOf, List.lookup])) hnp
    · exact .inl ⟨_, Marking.mem_set_self hi,
        (List.mem_erase_of_ne (Ne.symm ex)).mpr (by simp [rw1, rw0, Mw_eq])⟩
  | @erase _ _ i r hi _ hp _ _ _ =>
    cases hone hi
    have := hp 0x100
    simp [rw1, rw0, hw, heldOf, List.lookup] at this
  | @spendCheck _ _ i a t r o hi _ _ _ _ _ _ _ _ _ _ _ e =>
    cases hone hi
    subst e
    exact .inl ⟨{ rw1 with rel := some (t, a) }, Marking.mem_set_self hi,
      show 0x100 ∈ rw1.res by simp [rw1, rw0, Mw_eq]⟩
  | spendCommit hi _ _ hrel => cases hone hi; cases hrel
  | spendAbort hi _ hrel => cases hone hi; cases hrel

/-- The record once its reference is spent: nothing parked. -/
def rz : Marking := rw1.spend 0x100

theorem rz_parked (q : Nat) : rz.parked q = 0 := by
  by_cases e : q = 0x100
  · subst e; decide
  · simp [rz, Marking.spend, rw1, rw0, hw, heldOf, single, List.lookup, e,
      show (q == 256) = false from beq_eq_false_iff_ne.mpr e]

def sz (rd' : ByteReader) : GState := { sw2 rd' with marks := [rz] }

def rz1 : Marking := { rz with res := rz.res.erase 0x400 }
def sz1 (rd' : ByteReader) : GState := { sw2 rd' with marks := [rz1] }

def rz2 : Marking := { rz1 with res := rz1.res.erase 0x100 }
def sz2 (rd' : ByteReader) : GState := { sw2 rd' with marks := [rz2] }

theorem sz_unparked {g : GState} {r : Marking} (hm : g.marks = [r]) (hr : ∀ q, r.parked q = 0)
    (x : Nat) : ¬ g.AllParkedReach x :=
  not_reach fun q hq => by simp [GState.allParked, hm, hr] at hq

/-- **With nothing parked, the child and then the array are released**,
each a step of another thread (the release rule alone: `sz` is not a
state of the discipline). -/
theorem releases (rd' : ByteReader) :
    MarkCleanup A (fun _ => 0) (sz rd') (sz1 rd') ∧ MarkCleanup A (fun _ => 0) (sz1 rd') (sz2 rd') ∧
    OtherStep A [] Q (fun _ => 0) (fun _ => 0) (fun _ => 0)
      ⟨sz rd', fun _ => 0, fun _ => False, fun _ => False, none⟩
      ⟨sz1 rd', fun _ => 0, fun _ => False, fun _ => False, none⟩ := by
  have h1 : MarkCleanup A (fun _ => 0) (sz rd') (sz1 rd') :=
    .release (i := 0) (r := rz) rfl rfl (by simp [rz, Marking.spend, rw1, rw0, Mw_eq])
      (sz_unparked rfl rz_parked _) rfl
  have h2 : MarkCleanup A (fun _ => 0) (sz1 rd') (sz2 rd') :=
    .release (i := 0) (r := rz1) rfl rfl (by simp [rz1, rz, Marking.spend, rw1, rw0, Mw_eq])
      (sz_unparked (r := rz1) rfl (fun q => rz_parked q) _) rfl
  refine ⟨h1, h2, h1.otherStep rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun q => ?_)
    (fun q => ?_) (.of_nil rfl fun r a => List.count_eq_zero.mpr fun h => by
      obtain ⟨_, _, _, _, he⟩ := markResetLedger_mem h
      cases he) rfl⟩
  · simp [GState.markHeld, Marking.foreign, sz, rz_parked]
  · simp [GState.markHeld, Marking.foreign, GState.pendHeld, sz, sw2, rz_parked]
    rw [List.count_eq_zero.mpr fun h => by
      obtain ⟨_, _, _, _, he⟩ := markResetLedger_mem h
      cases he]
    exact Nat.zero_le _

/-- **The array stays marked after its release**, so no cleanup erases
the record: an erase asks for nothing marked, and a release keeps what
the record marked. -/
theorem released_marked (rd' : ByteReader) {c : Nat → Nat} {s' : GState}
    (h : MarkCleanup A c (sz2 rd') s') : (sz2 rd').Marked 0x100 ∧ s'.Marked 0x100 := by
  have hd : rz2.done = [0x100] := by decide
  have hm : (sz2 rd').Marked 0x100 := ⟨rz2, List.mem_singleton_self _, by rw [hd]; simp⟩
  refine ⟨hm, ?_⟩
  have hone : ∀ {i : Nat} {r : Marking}, (sz2 rd').marks[i]? = some r → r = rz2 := fun hi => by
    have := List.mem_of_getElem? hi
    simpa [sz2] using this
  cases h with
  | spendLive hi _ ha =>
    cases hone hi; simp [rz2, rz1, rz_parked] at ha
  | spendDel hi _ ha =>
    cases hone hi; simp [rz2, rz1, rz_parked] at ha
  | release hi hf hx hnp e =>
    subst e
    exact (MarkCleanup.release (A := A) hi hf hx hnp rfl).marked.2 hm (by simp [sz2, sw2])
  | erase hi _ _ _ hdn _ =>
    cases hone hi; rw [hd] at hdn; cases hdn
  | spendCheck hi _ ha =>
    cases hone hi; simp [rz2, rz1, rz_parked] at ha
  | spendCommit hi _ ha =>
    cases hone hi; simp [rz2, rz1, rz_parked] at ha
  | spendAbort hi _ hrel => cases hone hi; cases hrel

/-! ## The call's own marking (`OwnStepM.walk`)

The sticky reset of the first section, run by the call: the record is the
call's own (`Marking.byCall`), parking the call's reference to the lone
object. Its start, iteration and finish are own steps (`OwnStepM.walk`,
consuming and producing nothing), and the run of them is accounted
(`TRun.accounting`) with no logical change: each step is `MarkAccounted`,
the iteration's count write `markMtRc`'s, its ledger the reset's
correction (`markResetLedger`). -/

/-- The call's record, as `MarkSplit.start` appends it. -/
def rc0 : Marking := ⟨0x100, [0x100], [0x100], markWorklistInline, [], [], false, hs, true, none⟩

def rc1 : Marking := { rc0 with todo := ts1.todo, cap := ts1.cap, reqs := ts1.reqs, done := ts1.done }

def cg1 (rd : ByteReader) : GState := { ss0 rd with marks := [rc0] }

def cg2 (rd' : ByteReader) : GState :=
  ⟨Vs1, rd', hs, [] ++ markResetLedger (Vr cs).heap [0x100] hs [] [0x100], [], [], [], [], [rc1], []⟩

/-- The call's run states: it holds the one reference the record parks. -/
def cr (g : GState) : RunState := ⟨g, hs, fun _ => False, fun _ => False, none⟩

/-- An own walk step from a split step of the call's record. -/
theorem walkStep {g g' : GState} (h : MarkSplit A Q g g')
    (hoth : g'.marks.filter (fun r => !r.byCall) = g.marks.filter (fun r => !r.byCall))
    (hcalls : ∀ r ∈ g.marks ++ g'.marks, r.byCall = true → r.failed = false ∧ ∀ q, r.parked q ≤ hs q)
    (hone : (g'.marks.filter (·.byCall)).length ≤ 1) :
    OwnStep A [] Q (fun _ => 0) (fun _ => 0) (fun _ => 0) (cr g) (cr g') :=
  .walk h hoth hcalls hone rfl rfl rfl rfl rfl

theorem callRun_steps : ∃ rd rd',
    MarkSplit A Q (ss0 rd) (cg1 rd) ∧ MarkSplit A Q (cg1 rd) (cg2 rd') ∧
    MarkSplit A Q (cg2 rd') (ss3 rd') ∧
    OwnStep A [] Q (fun _ => 0) (fun _ => 0) (fun _ => 0) (cr (ss0 rd)) (cr (cg1 rd)) ∧
    OwnStep A [] Q (fun _ => 0) (fun _ => 0) (fun _ => 0) (cr (cg1 rd)) (cr (cg2 rd')) ∧
    OwnStep A [] Q (fun _ => 0) (fun _ => 0) (fun _ => 0) (cr (cg2 rd')) (cr (ss3 rd')) ∧
    (cg2 rd').L = [.reset 0x100 0x10000000] ∧ (Vr cs).WF A rd ∧
    ∀ x, (x < 0x100 ∨ 0x100 + 4 ≤ x) → rd' x = rd x := by
  obtain ⟨rd, hV⟩ := wfS
  obtain ⟨rd', hw⟩ := markWrites_exists (Vr cs) rd markMtRc (M := [0x100]) (by decide)
  have hV' : Vs1.WF A rd' := hV.markWrites (by simp [LeanHeap.Live, os_at])
    (fun c hc o ho => by
      simp only [List.mem_singleton] at hc; subst hc; rw [os_at] at ho; cases ho; unfold RcRange; decide) hw
  have hpriv : ∀ x, ¬ (cg1 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.allParked, cg1, ss0, rc0] at h
    · have h1 := mem_of_lookup (l := lr cs) ho
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1; exact absurd h0 (by decide)
  have h01 : MarkSplit A Q (ss0 rd) (cg1 rd) :=
    .start (parked := hs) (byCall := true) os_at (by decide) (show 0 < hs 0x100 by decide)
      (markSetR (by decide)) preS
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt os_at) rfl
  have hst : MarkStep isUnshared markMtRc (rc0.walk (cg1 rd).V.heap) ts1 :=
    .mark (x := 0x100) (rest := []) (o := os) rfl (by decide) os_at (by decide)
  have h12 : MarkSplit A Q (cg1 rd) (cg2 rd') :=
    .step (i := 0) rfl rfl rfl hst (fun _ => ⟨List.not_mem_nil, hV.countWordAt os_at⟩)
      (fun y hy => by
        simp only [ts1, rc0, rs0, os, ObjBody.markPushList, ObjBody.fields, List.foldl_nil,
          List.nil_append, List.length_nil, List.drop_zero, List.mem_singleton] at hy
        subst hy
        exact ⟨List.mem_singleton_self _, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      (supportR cs) hw rfl rfl rfl rfl rfl rfl rfl rfl
  have h23 : MarkSplit A Q (cg2 rd') (ss3 rd') :=
    .finish (i := 0) rfl rfl rfl
      (fun m hm => by
        simp only [rc1, ts1, rc0, rs0, os, ObjBody.markPushList, ObjBody.fields, List.foldl_nil,
          List.nil_append, List.mem_singleton] at hm
        subst hm
        have ho : Vs1.heap 0x100 = some (⟨markMtRc cs, 8, 0, 0⟩, .ctor [] []) := by decide
        exact ⟨_, ho, hV'.1.objAt ho, fun _ => rfl, fun b hb => by
          simp [ObjBody.refs, ObjBody.fields] at hb⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x h => h.elim (fun h => absurd h (GState.not_reserved_nil rfl x))
        fun h => absurd h (GState.not_marked_nil rfl x)) (by decide) rfl
  have hc : ∀ q, hs q ≤ hs q := fun _ => Nat.le_refl _
  refine ⟨rd, rd', h01, h12, h23, walkStep h01 rfl ?_ (by simp [cg1, ss0, rc0]),
    walkStep h12 rfl ?_ (by simp [cg2, rc1, rc0]), walkStep h23 rfl ?_ (by simp [ss3, ss2]),
    show [] ++ _ = _ from (List.nil_append _).trans
      (markResetLedger_single (o := os) os_at (by decide) (by decide) (by decide)), hV,
      fun x hx => hw.2.1 x fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hx⟩
  · intro r hr _; simp only [ss0, cg1, List.nil_append, List.mem_singleton] at hr; subst hr
    exact ⟨rfl, hc⟩
  · intro r hr _; simp only [cg1, cg2, ss0, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, hc⟩
  · intro r hr _; simp only [cg2, ss3, ss2, List.append_nil, List.mem_singleton] at hr; subst hr
    exact ⟨rfl, hc⟩

/-- **The call's own marking, accounted**: from a state of the global
invariant, the run of its three walk steps is accounted (`TRun.accounting`,
every own step, the walk's `MarkAccounted`) with no logical change. -/
example : ∃ rd rd' tr d,
    ARun (OwnStep A [] Q (fun _ => 0)) (fun _ _ _ _ => False) tr (fun _ => 0) (fun _ => 0) d
      (cr (ss0 rd)) (cr (ss3 rd')) ∧ ∀ a, d a = 0 := by
  obtain ⟨rd, rd', m01, m12, m23, h01, h12, h23, -⟩ := callRun_steps
  have hinv₀ : (cr (ss0 rd)).g.Inv :=
    show GlobalInv (Vr cs) hs [] [] from
      ⟨globalCount_of_check (l := lr cs) (by decide), fun _ h => by cases h⟩
  have hinv₁ := m01.inv hinv₀
  have hinv₂ := m12.inv hinv₁
  have ht : TRun (fun c p s₁ s₂ => OwnStep A [] Q (fun _ => 0) c p s₁ s₂ ∧ s₁.g.Inv)
      (fun _ _ _ _ => False) _ _ _ (cr (ss0 rd)) (cr (ss3 rd')) :=
    .own ⟨h01, hinv₀⟩ (.own ⟨h12, hinv₁⟩ (.own ⟨h23, hinv₂⟩ (.done _)))
  obtain ⟨d, hd⟩ := ht.accounting
  -- each step is `MarkAccounted`, with no change
  have hm : ∀ {H H' : LeanHeap} {L L' : List InFlight} (N S : List Nat),
      H' = H.markRc N markMtRc → L' = L ++ markResetLedger H S hs L N →
      OwnStepAccounted H L H' L' (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    fun N S hH hL => .inr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, N, S, hs, hH, hL⟩
  have hnil : ∀ (H : LeanHeap) (L : List InFlight), L = L ++ markResetLedger H [] hs L [] :=
    fun H L => by simp [markResetLedger]
  have r : ARun (OwnStep A [] Q (fun _ => 0)) (fun _ _ _ _ => False) _ _ _ _ (cr (ss0 rd)) (cr (ss3 rd')) :=
    .own h01 (hm [] [] LeanHeap.markRc_nil.symm (hnil _ _))
      (.own h12 (hm [0x100] [0x100] rfl rfl)
        (.own h23 (hm [] [] LeanHeap.markRc_nil.symm (hnil _ _)) (.done _)))
  refine ⟨rd, rd', _, d, hd, fun a => ?_⟩
  rw [hd.unique r]; rfl

/-- The call's entry state is one of the discipline: it holds every
reference, protects nothing, and nothing is marked. -/
theorem crDisc (rd : ByteReader) : Discipline Q (fun _ => 0) (cr (ss0 rd)) where
  noCallLoan _ h := by cases h
  inv := show GlobalInv (Vr cs) hs [] [] from
    ⟨globalCount_of_check (l := lr cs) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => Nat.le_refl _
  committed := RunState.committed_of_nil rfl fun q => Nat.le_refl _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [cr, ss0])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by simp [cr, ss0] at h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [cr, ss0]) fun _ _ => by simp [cr, ss0]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The discipline across the call's own marking**: from the entry, the
start and the iteration keep it (`OwnStep.discipline`), the call's record
in progress (not idle, its parked reference the call's, `callParked`,
`callMark`), and the finish returns to an idle state of the discipline. -/
example : ∃ rd' : ByteReader, Discipline Q (fun _ => 0) (cr (cg2 rd')) ∧ ¬ (cr (cg2 rd')).g.CallIdle ∧
    (cr (cg2 rd')).g.callParked 0x100 = hs 0x100 ∧ Discipline Q (fun _ => 0) (cr (ss3 rd')) ∧
    (cr (ss3 rd')).g.CallIdle := by
  obtain ⟨rd, rd', -, -, -, h01, h12, h23, -⟩ := callRun_steps
  have hd₁ := (h01.discipline (crDisc rd)).2.1
  have hd₂ := (h12.discipline hd₁).2.1
  refine ⟨rd', hd₂, fun h => absurd (h rc1 (by simp [cr, cg2])) (by decide), ?_,
    (h23.discipline hd₂).2.1, GState.callIdle_nil rfl⟩
  simp [GState.callParked, cr, cg2, rc1, rc0]

/-- **The call's own `lean_mark_mt` realized** (`MarkMtCall.realize_ret`):
the start, the iteration (the call still marking after it) and the
finish (idle again) leave the sticky reset's object, the start's record's
one reserved object, at `markMtRc` of its count at the entry, its count
word so written. -/
example : ∃ rd' : ByteReader, (ss3 rd').V.heap 0x100 = some (⟨markMtRc cs, 8, 0, 0⟩, .ctor [] []) ∧
    BytesAt (ss3 rd').rd 0x100 (rcBytes (markMtRc cs)) := by
  obtain ⟨rd, rd', -, -, -, h01, h12, h23, -⟩ := callRun_steps
  have hn₁ : ¬ (cr (cg1 rd)).g.CallIdle := fun h => absurd (h rc0 (by simp [cr, cg1])) (by decide)
  have hn₂ : ¬ (cr (cg2 rd')).g.CallIdle := fun h => absurd (h rc1 (by simp [cr, cg2])) (by decide)
  obtain ⟨w, M, ⟨r, hr, -, hw, hM⟩, -, hH, hB⟩ :=
    MarkMtCall.realize_ret (Ψ := []) (crDisc rd) (GState.callIdle_nil rfl) h01 hn₁
      (.own ⟨h12, hn₂⟩ (.done _)) h23 (GState.callIdle_nil rfl)
  simp only [cr, cg1, List.mem_singleton] at hr
  subst hr
  have hx : 0x100 ∈ M := by rw [← hM]; exact List.mem_singleton_self _
  refine ⟨rd', ?_, hB 0x100 hx os os_at⟩
  have h := hH 0x100 hx
  simp only [cr] at h
  have h0 : (ss0 rd).V.heap 0x100 = some os := os_at
  rw [h]
  simp only [LeanHeap.markRc, hx, ↓reduceIte, h0]
  rfl

/-! ## The callee's marking parks its frame's reference

A leaf at count 2 whose caller keeps one reference over the call and
passes the other: the call holds one (`mine`), its frame the other
(`hf`), and the call's own `lean_mark_mt` parks both, as the runtime's
does (`OwnStepM.walk`'s `parked ≤ mine + hf`; at `parked ≤ mine` the
start would be no own step). -/

def c2 : Int := 2

def h2 : Nat → Nat := heldOf [(0x100, 2)]

/-- One reference to the leaf: the call's, and its frame's. -/
def one : Nat → Nat := heldOf [(0x100, 1)]

def o2 : Obj := (⟨c2, 8, 0, 0⟩, .ctor [] [])

/-- The call's record: it parks both references. -/
def rk0 : Marking := ⟨0x100, [0x100], [0x100], markWorklistInline, [], [], false, h2, true, none⟩

def kg0 (rd : ByteReader) : GState := ⟨Vr c2, rd, h2, [], [], [], [], [], [], []⟩

def kg1 (rd : ByteReader) : GState := { kg0 rd with marks := [rk0] }

/-- The call's run states: it holds one reference. -/
def kr (g : GState) : RunState := ⟨g, one, fun _ => False, fun _ => False, none⟩

theorem o2_at : (Vr c2).heap 0x100 = some o2 := rfl

theorem wfK : ∃ rd, (Vr c2).WF A rd := by
  obtain ⟨rd, hE, hW⟩ := HeapListOK.encodes_within (A := A) (l := lr c2) (by simp [lr]) (by decide)
  exact ⟨rd, hE, List.nodup_nil, by simp [Vr, AllocView.ofHeap], by simp [Vr, AllocView.ofHeap],
    by simp [Vr, AllocView.ofHeap], hW⟩

theorem preK : MarkPre isUnshared 0x100 (Vr c2) := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := lr c2) ho
  simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1; simp

/-- The leaf's two references: the call's and its frame's. -/
theorem h2_le (q : Nat) : h2 q ≤ one q + one q := by
  by_cases h : q = 0x100
  · subst h; decide
  · have e : (q == 0x100) = false := by simp [h]
    simp [h2, one, heldOf, List.lookup, e]

/-- The call's reference and its frame's are among the threads'. -/
theorem one_le (q : Nat) : one q + one q ≤ h2 q := by
  by_cases h : q = 0x100
  · subst h; decide
  · have e : (q == 0x100) = false := by simp [h]
    simp [h2, one, heldOf, List.lookup, e]

/-- The call's entry state is one of the discipline: the call and its
frame hold the leaf's two references, nothing protected or marked. -/
theorem krDisc (rd : ByteReader) : Discipline Q one (kr (kg0 rd)) where
  noCallLoan _ h := by cases h
  inv := show GlobalInv (Vr c2) h2 [] [] from
    ⟨globalCount_of_check (l := lr c2) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => one_le q
  committed := RunState.committed_of_nil rfl fun q => one_le q
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [kr, kg0])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by simp [kr, kg0] at h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [kr, kg0]) fun _ _ => by simp [kr, kg0]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The callee marks a leaf its caller also holds**: the start of the
call's own marking of the count-2 leaf is an own step (`OwnStepM.walk`)
parking both references, one more than the call's (`callParked`
exceeds `mine`), and it keeps the discipline (`OwnStep.discipline`). -/
theorem parks_frame : ∃ rd, OwnStep A [] Q one (fun _ => 0) (fun _ => 0) (kr (kg0 rd)) (kr (kg1 rd)) ∧
    (kr (kg1 rd)).g.callParked 0x100 = 2 ∧ (kr (kg1 rd)).mine 0x100 = 1 ∧
    Discipline Q one (kr (kg1 rd)) := by
  obtain ⟨rd, hV⟩ := wfK
  have hpriv : ∀ x, ¬ (kg1 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.allParked, kg1, kg0, rk0, h2, heldOf, List.lookup] at h
    · have h1 := mem_of_lookup (l := lr c2) ho
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1; exact absurd h0 (by decide)
  have h01 : MarkSplit A Q (kg0 rd) (kg1 rd) :=
    .start (parked := h2) (byCall := true) o2_at (by decide) (show 0 < h2 0x100 by decide)
      (markSetR (by decide)) preK
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt o2_at) rfl
  have hw : OwnStep A [] Q one (fun _ => 0) (fun _ => 0) (kr (kg0 rd)) (kr (kg1 rd)) :=
    .walk h01 rfl (fun r hr _ => by
      simp only [kr, kg0, kg1, List.nil_append, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, h2_le⟩) (by simp [kr, kg1, kg0, rk0]) rfl rfl rfl rfl rfl
  exact ⟨rd, hw, by simp [GState.callParked, kr, kg1, kg0, rk0, h2, heldOf, List.lookup],
    show one 0x100 = 1 by decide, (hw.discipline (krDisc rd)).2.1⟩

end LeanObjectModelTests.MarkSplit
