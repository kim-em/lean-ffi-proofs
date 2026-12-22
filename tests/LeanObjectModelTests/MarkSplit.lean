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
  `Marked`, so no other reference sees it (`GState.Sees`' root) and no
  write may publish it into a shared object (`EnvStep.write`'s premise),
  while with the record gone both would hold; no split step erases the
  record before the child is marked; the marking thread's parked
  reference is no other thread's to drop, and the child, reserved, is
  reached through no reference the other threads use;
- a caught failure: the iteration that makes the first growth request
  fails, the record is kept, failed, its objects reserved, the child
  reserved and not marked, no split step changes it, and the run
  realizes `MarkResults`' `failed` state (`MarkSplit.realize_failed`).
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
def rs0 : Marking := ⟨0x100, [0x100], [0x100], markWorklistInline, [], [], false, hs⟩

/-- The walk after its one iteration. -/
def ts1 : MarkWalk := os.2.markPushList.foldl MarkWalk.push
  ⟨(Vr cs).heap.setRc 0x100 (markMtRc os.1.rc), [], rs0.cap, rs0.reqs, rs0.done ++ [0x100]⟩

def rs1 : Marking := { rs0 with todo := ts1.todo, cap := ts1.cap, reqs := ts1.reqs, done := ts1.done }

def ss0 (rd : ByteReader) : GState := ⟨Vr cs, rd, hs, [], [], [], [], [], []⟩

def ss1 (rd : ByteReader) : GState := { ss0 rd with marks := [rs0] }

def Vs1 : AllocView := { Vr cs with heap := (Vr cs).heap.markRc [0x100] markMtRc }

def ss2 (rd' : ByteReader) : GState :=
  ⟨Vs1, rd', hs, [] ++ markResetLedger (Vr cs).heap [0x100] hs [] [0x100], [], [], [], [], [rs1]⟩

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
    · simp [GState.markHeld, ss1, ss0, rs0] at h
    · have h1 := mem_of_lookup (l := lr cs) ho
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1; exact absurd h0 (by decide)
  have h01 : MarkSplit A Q (ss0 rd) (ss1 rd) :=
    .start (parked := hs) os_at (by decide) (show 0 < hs 0x100 by decide) (markSetR (by decide)) preS
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hst : MarkStep isUnshared markMtRc (rs0.walk (ss1 rd).V.heap) ts1 :=
    .mark (x := 0x100) (rest := []) (o := os) rfl (by decide) os_at (by decide)
  have h12 : MarkSplit A Q (ss1 rd) (ss2 rd') :=
    .step (i := 0) rfl rfl rfl hst (fun _ => ⟨List.not_mem_nil, hV.countWordAt os_at⟩)
      (fun y hy => by
        simp only [ts1, rs0, os, ObjBody.markPushList, ObjBody.fields, List.foldl_nil,
          List.nil_append, List.length_nil, List.drop_zero, List.mem_singleton] at hy
        subst hy
        exact ⟨List.mem_singleton_self _, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      (supportR cs) hw rfl rfl rfl rfl rfl rfl rfl
  have h23 : MarkSplit A Q (ss2 rd') (ss3 rd') :=
    .finish (i := 0) rfl rfl rfl
      (fun m hm => by
        simp only [rs1, ts1, rs0, os, ObjBody.markPushList, ObjBody.fields, List.foldl_nil,
          List.nil_append, List.mem_singleton] at hm
        subst hm
        have ho : Vs1.heap 0x100 = some (⟨markMtRc cs, 8, 0, 0⟩, .ctor [] []) := by decide
        exact ⟨_, ho, hV'.1.objAt ho, fun _ => rfl, fun b hb => by
          simp [ObjBody.refs, ObjBody.fields] at hb⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl fun x h => absurd h (GState.not_reserved_nil rfl x)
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

def rp0 : Marking := ⟨0x100, [0x100, 0x200], [0x100], markWorklistInline, [], [], false, hp⟩

/-- The walk after the iteration that marks the parent `R`: `C` and `S`
pushed, `C`'s count not yet written. -/
def tp1 : MarkWalk := op.2.markPushList.foldl MarkWalk.push
  ⟨V.heap.setRc 0x100 (markMtRc op.1.rc), [], rp0.cap, rp0.reqs, rp0.done ++ [0x100]⟩

def rp1 : Marking := { rp0 with todo := tp1.todo, cap := tp1.cap, reqs := tp1.reqs, done := tp1.done }

def sp0 (rd : ByteReader) : GState := ⟨V, rd, heldOf hl, [], [], [], [], [], []⟩

def sp1 (rd : ByteReader) : GState := { sp0 rd with marks := [rp0] }

def Vp1 : AllocView := { V with heap := V.heap.markRc [0x100] markMtRc }

def sp2 (rd' : ByteReader) : GState :=
  ⟨Vp1, rd', heldOf hl, [] ++ markResetLedger V.heap [0x100, 0x200, 0x300] (heldOf hl) [] [0x100],
    [], [], [], [], [rp1]⟩

theorem op_at : V.heap 0x100 = some op := rfl

/-- What the root of `GState.Sees` asks of a shared object, and what
`EnvStep.write` asks of a reference it stores into a shared object. -/
def Publishable (g : GState) (y : Nat) : Prop :=
  ∃ o, g.V.heap y = some o ∧ isUnshared o.1.rc = false ∧ ¬ g.Marked y

/-- **A pause between a parent and its child**: the start and the
iteration that marks `R` are split steps; after it `R`'s count reads
shared (`-1`) and `C`'s is still `1`, `R` is marked and `C` reserved,
not marked. `R` is not publishable (not a root of what other references
see, and not storable into a shared object), though it would be with the
record gone; and no split step erases the record before the walk ends. -/
theorem pause : ∃ rd rd', MarkSplit A Q (sp0 rd) (sp1 rd) ∧ MarkSplit A Q (sp1 rd) (sp2 rd') ∧
    (Vp1.heap 0x100).map (·.1.rc) = some (-1) ∧ (Vp1.heap 0x200).map (·.1.rc) = some 1 ∧
    (sp2 rd').Marked 0x100 ∧ ¬ (sp2 rd').Marked 0x200 ∧ (sp2 rd').Reserved 0x200 ∧
    0x200 ∈ rp1.todo ∧ ¬ Publishable (sp2 rd') 0x100 ∧
    ¬ (∃ o, (sp2 rd').V.heap 0x100 = some o ∧ isUnshared o.1.rc = false ∧
      (o.1.rc = 0 ∨ ¬ (sp2 rd').Marked 0x100)) ∧
    Publishable { sp2 rd' with marks := [] } 0x100 ∧
    ∀ s', MarkSplit A Q (sp2 rd') s' → s'.marks ≠ [] := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨rd', hw⟩ := markWrites_exists V rd markMtRc (M := [0x100]) (by decide)
  have hS : Support V.heap [0x100, 0x200, 0x300] := ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩
  -- parked, `R` and `C` are reached through no reference in use: the other
  -- thread's `S` has no slot
  have hroots : ∀ r, ((sp1 rd).markHeld r < (sp1 rd).held r ∨
      (∃ o, (sp1 rd).V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ (sp1 rd).D) → r = 0x300 := by
    intro r hr
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp only [GState.markHeld, sp1, sp0, rp0, List.map_cons, List.map_nil, List.sum_cons,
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
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hst : MarkStep isUnshared markMtRc (rp0.walk (sp1 rd).V.heap) tp1 :=
    .mark (x := 0x100) (rest := []) (o := op) rfl (by decide) op_at (by decide)
  have h12 : MarkSplit A Q (sp1 rd) (sp2 rd') :=
    .step (i := 0) rfl rfl rfl hst (fun _ => ⟨List.not_mem_nil, hV.countWordAt op_at⟩)
      (fun y hy => by
        have : tp1.done.drop rp0.done.length = [0x100] := by decide
        rw [this, List.mem_singleton] at hy
        subst hy
        exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      hS hw rfl rfl rfl rfl rfl rfl rfl
  have hd : rp1.done = [0x100] := by decide
  have hmk : (sp2 rd').Marked 0x100 := ⟨rp1, List.mem_singleton_self _, by rw [hd]; simp⟩
  have hrc : Vp1.heap 0x100 = some (⟨-1, 24, 2, 0⟩, op.2) := by decide
  refine ⟨rd, rd', h01, h12, by decide, by decide, hmk, ?_, ⟨rp1, List.mem_singleton_self _, by decide⟩,
    by decide, fun ⟨o, ho, _, hn⟩ => hn hmk, fun ⟨o, ho, _, hn⟩ => ?_, ⟨_, hrc, by decide,
      fun ⟨_, h, _⟩ => by cases h⟩, keeps_record rfl (by decide)⟩
  · rintro ⟨r, hr, hx⟩
    simp only [sp2, List.mem_singleton] at hr
    subst hr; rw [hd] at hx; simp at hx
  · change Vp1.heap 0x100 = some o at ho
    rw [hrc] at ho; cases ho
    rcases hn with h | h
    · cases h
    · exact h hmk

/-- The paused state as a call's: the call holds nothing. -/
def rsp (rd' : ByteReader) : RunState := ⟨sp2 rd', fun _ => 0, fun _ => False, fun _ => False⟩

/-- **The parked reference is no other thread's to drop**: a step of
another thread consuming the marking thread's reference to `R` is no
`OtherStep` (`notCall`, the parked references beside the threads'). -/
theorem parked_drop_rejected (rd' : ByteReader) {p : Nat → Nat} {s' : RunState} :
    ¬ OtherStep A Q (fun _ => 0) (single 0x100) p (rsp rd') s' := by
  intro h
  have h1 := h.notCall 0x100
  have h2 := Nat.le_max_left ((rsp rd').g.markHeld 0x100) (s'.g.markHeld 0x100)
  have e : (rsp rd').g.markHeld 0x100 = 1 := by
    simp [rsp, sp2, rp1, rp0, GState.markHeld, hp, heldOf, List.lookup]
  have e' : (rsp rd').g.held 0x100 = 1 := by simp [rsp, sp2, heldOf, hl, List.lookup]
  rw [single_self] at h1
  omega

/-- **The paused child is private**: `C`, reserved and not yet marked, is
reached through no reference the other threads use (`OtherAccessible`),
so no other thread's step changes it, acquires it or stores it
(`OtherStep.access`, `OtherStep.stores`). -/
theorem paused_private (rd' : ByteReader) : ¬ OtherAccessible (fun _ => 0) (rsp rd') 0x200 := by
  intro h
  have := reach_sub (S := (· = 0x300)) (fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp only [rsp, GState.markHeld, sp2, rp1, rp0, List.map_cons, List.map_nil, List.sum_cons,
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
  | @fail j r' _ _ _ _ hi hfl =>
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

def rw0 : Marking := ⟨0x100, Mw, [0x100], markWorklistInline, [], [], false, hw⟩

/-- The walk after the iteration that marks the array: its 17th push
makes the first growth request. -/
def tw1 : MarkWalk := ow.2.markPushList.foldl MarkWalk.push
  ⟨W.heap.setRc 0x100 (markMtRc ow.1.rc), [], rw0.cap, rw0.reqs, rw0.done ++ [0x100]⟩

/-- The record `MarkSplit.fail` leaves: failed, its worklist dropped. -/
def rw1 : Marking :=
  { rw0 with todo := [], cap := tw1.cap, reqs := tw1.reqs, done := tw1.done, failed := true }

def sw0 (rd : ByteReader) : GState := ⟨W, rd, hw, [], [], [], [], [], []⟩

def sw1 (rd : ByteReader) : GState := { sw0 rd with marks := [rw0] }

def Ww1 : AllocView := { W with heap := W.heap.markRc [0x100] markMtRc }

def sw2 (rd' : ByteReader) : GState :=
  ⟨Ww1, rd', hw, [] ++ markResetLedger W.heap [0x100, 0x400] hw [] [0x100], [], [], [], [], [rw1]⟩

theorem ow_at : W.heap 0x100 = some ow := rfl

/-- **A caught failure, split**: the start and the iteration whose
pushes make the first growth request (`MarkSplit.fail`) are split steps;
the record is kept, failed, the array marked and the child reserved and
not marked, so neither is publishable; no split step changes the record;
and the run realizes `MarkResults`' `failed` state, the state a caller
catching `std::bad_alloc` sees. -/
theorem caught : ∃ rd rd', MarkSplit A Q (sw0 rd) (sw1 rd) ∧ MarkSplit A Q (sw1 rd) (sw2 rd') ∧
    (sw2 rd').Marked 0x100 ∧ (sw2 rd').Reserved 0x400 ∧ ¬ (sw2 rd').Marked 0x400 ∧
    ¬ Publishable (sw2 rd') 0x100 ∧
    (∀ s', MarkSplit A Q (sw2 rd') s' → s'.marks[0]? = some rw1) ∧
    ∃ k, MarkResults isUnshared markMtRc 0x100 W rd (.failed k Ww1 rd') := by
  obtain ⟨rd, hV⟩ := wfW
  obtain ⟨rd', hwr⟩ := markWrites_exists W rd markMtRc (M := [0x100]) (by decide)
  have hS : Support W.heap [0x100, 0x400] := ⟨by decide, fun a ha => lookup_isSome_mem (l := lw) ha⟩
  -- the thread parks its one reference: nothing reaches the array or its child through another
  have hpriv : ∀ x, ¬ (sw1 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.markHeld, sw1, sw0, rw0] at h
    · have h1 := mem_of_lookup (l := lw) ho
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide)
  have h01 : MarkSplit A Q (sw0 rd) (sw1 rd) :=
    .start (parked := hw) ow_at (by decide) (show 0 < hw 0x100 by decide) markSetW preW
      (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
        not_reach fun _ h => List.not_mem_nil h⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hst : MarkStep isUnshared markMtRc (rw0.walk (sw1 rd).V.heap) tw1 :=
    .mark (x := 0x100) (rest := []) (o := ow) rfl (by decide) ow_at (by decide)
  have h12 : MarkSplit A Q (sw1 rd) (sw2 rd') :=
    .fail (i := 0) rfl rfl rfl hst (by decide) (fun _ => ⟨List.not_mem_nil, hV.countWordAt ow_at⟩)
      (fun y hy => by
        have : tw1.done.drop rw0.done.length = [0x100] := by decide
        rw [this, List.mem_singleton] at hy
        subst hy
        exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      hS hwr rfl rfl rfl rfl rfl rfl rfl
  have hd : rw1.done = [0x100] := by decide
  have hmk : (sw2 rd').Marked 0x100 := ⟨rw1, List.mem_singleton_self _, by rw [hd]; simp⟩
  obtain ⟨k, hk⟩ := MarkSplit.realize_failed (i := 0) (r' := rw1) hV.1 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (.step h12 rfl one_other (.refl _)) rfl rfl
  refine ⟨rd, rd', h01, h12, hmk, ⟨rw1, List.mem_singleton_self _, by decide⟩, ?_,
    fun ⟨o, ho, _, hn⟩ => hn hmk, failed_kept rfl rfl, k, hk⟩
  rintro ⟨r, hr, hx⟩
  simp only [sw2, List.mem_singleton] at hr
  subst hr; rw [hd] at hx; simp at hx

end LeanObjectModelTests.MarkSplit
