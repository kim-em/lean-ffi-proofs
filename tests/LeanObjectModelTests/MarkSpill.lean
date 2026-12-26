/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkSplit

/-!
# A spilling mark of the call's own, returning and failing

Non-vacuity of the lift's mark segment with growth requests
(`MarkSegment` at `reqs ≠ []`) and of its failing segment
(`MarkFailSegment`): a constructor with 17 object fields, each
`lean_box(0)` (its scalar area empty), its one reference the call's.
The walk's iteration that marks it pushes 17 words, the 17th into a
full inline worklist (`markWorklistInline`, 16 slots): a growth request
of 256 bytes (`MarkWalk.push`). Then:
- the request granted, the walk skips the 17 boxed scalars and finishes: the
  call's start, iteration, 17 skips and finish are a mark segment whose
  requests are `[256]`, a contract mark event (`MarkSegment.iRun_of_laid`,
  the root's domain and the scalar premise derived), and a run of the
  observation `[mark]` lifts to its end (`ILifts.run`);
- the request refused, the iteration is a `fail` step on the call's
  record: the start and the failure are a failing segment, prior `[]`,
  `n = 256`, whose end is the contract's `markFailed`
  (`MarkFailSegment.permitted_of_laid`), and the failure is no own step of the
  call's (`OwnStepM.walk` asks its records unfailed);
- a constructor with 33 object fields, 32 boxed scalars and an unshared
  child: its marking's 17th push makes a 256-byte request, granted, and
  its 33rd a 512-byte one, refused. The start and the failure are a
  failing segment with `prior = [256]`, `n = 512`, its end a permitted
  `markFailed`, the child (reserved, unmarked) kept.
-/

namespace LeanObjectModelTests.MarkSpill

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark
  LeanObjectModelTests.MarkSplit

private abbrev A : AddrProfile := .aarch64_va48

private abbrev Q : Nat → Prop := fun _ => False

/-- The root: a constructor with 17 object fields, each `lean_box(0)`. -/
def of : Obj := (⟨1, 144, 17, 0⟩, .ctor (List.replicate 17 1) [])

def lf : List (Nat × Obj) := [(0x100, of)]

def Vf : AllocView := .ofHeap (.ofList lf)

/-- The call holds the root's one reference. -/
def heldF : Nat → Nat := heldOf [(0x100, 1)]

theorem of_at : Vf.heap 0x100 = some of := rfl

theorem wfF : ∃ rd, Vf.WF A rd := by
  obtain ⟨rd, hE, hW⟩ := HeapListOK.encodes_within (A := A) (l := lf) (by simp [lf]) (by decide)
  exact ⟨rd, hE, List.nodup_nil, by simp [Vf, AllocView.ofHeap], by simp [Vf, AllocView.ofHeap],
    by simp [Vf, AllocView.ofHeap], hW⟩

theorem preF : MarkMtPre 0x100 Vf := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := lf) ho
  simp only [lf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1; simp [of]

theorem markSetF : MarkSet isUnshared Vf.heap 0x100 [0x100] := by
  have h := markSet_of_check (P := isUnshared) (H := Vf.heap) (r := 0x100) (fuel := 1) (by decide)
  rwa [show markClosure isUnshared Vf.heap 1 (markStart isUnshared Vf.heap 0x100) = [0x100] by decide]
    at h

theorem supportF : Support Vf.heap [0x100] :=
  ⟨by decide, fun a ha => lookup_isSome_mem (l := lf) ha⟩

/-! ## The walk -/

/-- The call's record, as `MarkSplit.start` appends it. -/
def r0 : Marking := ⟨0x100, [0x100], [0x100], markWorklistInline, [], [], false, heldF, true, none⟩

/-- The walk after the iteration that marks the root, its request met. -/
def tf1 : MarkWalk := of.2.markPushList.foldl MarkWalk.push
  ⟨Vf.heap.setRc 0x100 (markMtRc of.1.rc), [], r0.cap, r0.reqs, r0.done ++ [0x100]⟩

/-- **The iteration makes one growth request, of 256 bytes**, and leaves
the 17 scalars on the worklist. -/
theorem tf1_reqs : tf1.reqs = [256] := by decide

theorem tf1_todo : tf1.todo = List.replicate 17 1 := by decide

theorem tf1_done : tf1.done = [0x100] := by decide

/-- The record with `n` scalars left to skip. -/
def rk (n : Nat) : Marking :=
  { r0 with todo := List.replicate n 1, cap := tf1.cap, reqs := tf1.reqs, done := tf1.done }

/-- The record a refusal of the request leaves. -/
def rfail : Marking :=
  { r0 with todo := [], cap := 0, reqs := tf1.reqs.take 1, done := tf1.done, failed := true }

def L₁ : List InFlight := [] ++ markResetLedger Vf.heap [0x100] heldF [] [0x100]

def Vf1 : AllocView := { Vf with heap := Vf.heap.markRc [0x100] markMtRc }

/-- The marked root. -/
def ofm : Obj := (⟨markMtRc 1, 144, 17, 0⟩, .ctor (List.replicate 17 1) [])

def g0 (rd : ByteReader) : GState := ⟨Vf, rd, heldF, [], [], [], [], [], [], []⟩

def g1 (rd : ByteReader) : GState := { g0 rd with marks := [r0] }

def gk (rd' : ByteReader) (n : Nat) : GState := ⟨Vf1, rd', heldF, L₁, [], [], [], [], [rk n], []⟩

def gend (rd' : ByteReader) : GState := { gk rd' 0 with marks := [] }

def gfail (rd' : ByteReader) : GState := ⟨Vf1, rd', heldF, L₁, [], [], [], [], [rfail], []⟩

/-- The call's run states: it holds the root's reference. -/
def crf (g : GState) : RunState := ⟨g, heldF, fun _ => False, fun _ => False, none⟩

/-- The call state at the entry. -/
def csF (rd : ByteReader) : CallState := ⟨Vf, rd, heldF, [], []⟩

theorem supportF1 : Support Vf1.heap [0x100] := ⟨by decide, fun a ha => by
  by_cases h : a = 0x100
  · subst h; exact List.mem_singleton_self _
  · have e : Vf1.heap a = Vf.heap a := by simp [Vf1, LeanHeap.markRc, h]
    rw [e] at ha; exact lookup_isSome_mem (l := lf) ha⟩

theorem writes_nil (V : AllocView) (rd : ByteReader) : MarkWrites [] markMtRc V rd V rd :=
  ⟨by rw [LeanHeap.markRc_nil], fun _ _ => rfl, fun _ h => nomatch h⟩

theorem startF {rd : ByteReader} (hV : Vf.WF A rd) : MarkSplit A Q (g0 rd) (g1 rd) := by
  have hpriv : ∀ x, ¬ (g1 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.allParked, g1, g0, r0] at h
    · have h1 := mem_of_lookup (l := lf) ho
      simp only [lf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1; exact absurd h0 (by decide)
  exact .start (parked := heldF) (byCall := true) of_at (by decide) (show 0 < heldF 0x100 by decide)
    markSetF preF
    (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
      not_reach fun _ h => List.not_mem_nil h⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt of_at) rfl

theorem hstF {rd : ByteReader} : MarkStep isUnshared markMtRc (r0.walk (g1 rd).V.heap) tf1 :=
  .mark (x := 0x100) (rest := []) (o := of) rfl (by decide) of_at (by decide)

theorem hyF {rd : ByteReader} (hV : Vf.WF A rd) :
    ∀ y ∈ tf1.done.drop r0.done.length, y ∈ r0.res ∧ ¬ Q y ∧ ∀ o, (g1 rd).V.heap y = some o →
      ObjAt A (g1 rd).rd y o ∧ ∀ z, (g1 rd).L.count (.stale y z) = 0 := fun y hy => by
  rw [tf1_done] at hy
  have e : y = 0x100 := by simpa [r0] using hy
  subst e
  exact ⟨List.mem_singleton_self _, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩

/-- The iteration that marks the root, its request met. -/
theorem markF {rd rd' : ByteReader} (hV : Vf.WF A rd) (hw : MarkWrites [0x100] markMtRc Vf rd Vf1 rd') :
    MarkSplit A Q (g1 rd) (gk rd' 17) :=
  .step (i := 0) rfl rfl rfl hstF (fun _ => ⟨List.not_mem_nil, hV.countWordAt of_at⟩) (hyF hV)
    supportF hw rfl rfl rfl rfl rfl rfl rfl rfl

/-- The iteration that marks the root, its request refused. -/
theorem failF {rd rd' : ByteReader} (hV : Vf.WF A rd) (hw : MarkWrites [0x100] markMtRc Vf rd Vf1 rd') :
    MarkSplit A Q (g1 rd) (gfail rd') :=
  .fail (i := 0) (k := 1) rfl rfl rfl hstF ⟨by decide, by decide⟩
    (fun _ => ⟨List.not_mem_nil, hV.countWordAt of_at⟩) (hyF hV) supportF hw rfl rfl rfl rfl rfl rfl
    rfl rfl

/-- A skip of a scalar. -/
theorem skipF (rd' : ByteReader) (n : Nat) : MarkSplit A Q (gk rd' (n + 1)) (gk rd' n) :=
  .step (i := 0) rfl rfl rfl (.skip rfl (.inl (by decide))) (fun h => absurd (by decide) h)
    (fun y hy => nomatch (show y ∈ ([] : List Nat) from hy)) supportF1 (writes_nil _ _) rfl
    (show L₁ = L₁ ++ markResetLedger Vf1.heap [0x100] heldF L₁ [] by simp [markResetLedger])
    rfl rfl rfl rfl rfl rfl

theorem finishF {rd' : ByteReader} (hV' : Vf1.WF A rd') : MarkSplit A Q (gk rd' 0) (gend rd') := by
  have hrefs : (ofm.2).refs = [] := by decide
  exact .finish (i := 0) rfl rfl rfl
    (fun m hm => by
      have e : m = 0x100 := by simpa [rk, tf1_done] using hm
      subst e
      have ho : Vf1.heap 0x100 = some ofm := by decide
      exact ⟨_, ho, hV'.1.objAt ho, fun _ => rfl, fun b hb => by rw [hrefs] at hb; cases hb⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun x h => h.elim (fun h => absurd h (GState.not_reserved_nil rfl x))
      fun h => absurd h (GState.not_marked_nil rfl x)) (by decide) rfl

/-- An own walk step from a split step of the call's record. -/
theorem walkF {g g' : GState} (h : MarkSplit A Q g g')
    (hoth : g'.marks.filter (fun r => !r.byCall) = g.marks.filter (fun r => !r.byCall))
    (hcalls : ∀ r ∈ g.marks ++ g'.marks, r.byCall = true → r.failed = false ∧ ∀ q, r.parked q ≤ heldF q)
    (hone : (g'.marks.filter (·.byCall)).length ≤ 1) :
    OwnStep A [] Q (fun _ => 0) (fun _ => 0) (fun _ => 0) (crf g) (crf g') :=
  .walk h hoth hcalls hone rfl rfl rfl rfl rfl

theorem busy_gk (rd' : ByteReader) (n : Nat) : ¬ (crf (gk rd' n)).g.CallIdle := fun h =>
  absurd (h (rk n) (List.mem_singleton_self _)) (by simp [rk, r0])

theorem busy_g1 (rd : ByteReader) : ¬ (crf (g1 rd)).g.CallIdle := fun h =>
  absurd (h r0 (List.mem_singleton_self _)) (by simp [r0])

/-- The skips, as the call's own steps leaving it busy. -/
theorem skipsF (rd' : ByteReader) : ∀ n, ∃ c p,
    GRun (fun c p a b => OwnStep A [] Q (fun _ => 0) c p a b ∧ ¬ b.g.CallIdle)
      (OtherStep A [] Q (fun _ => 0)) c p (crf (gk rd' n)) (crf (gk rd' 0))
  | 0 => ⟨_, _, .done _⟩
  | n + 1 => by
    obtain ⟨c, p, h⟩ := skipsF rd' n
    refine ⟨_, _, .own ⟨walkF (skipF rd' n) rfl (fun r hr _ => ?_) (by simp [gk, rk, r0]), busy_gk rd' n⟩ h⟩
    simp only [gk, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, fun _ => Nat.le_refl _⟩

/-- The call's entry state is one of the discipline: it holds the root's
reference, protects nothing, and nothing is marked. -/
theorem discF (rd : ByteReader) : Discipline Q (fun _ => 0) (crf (g0 rd)) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv Vf heldF [] [] from
    ⟨globalCount_of_check (l := lf) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => Nat.le_refl _
  committed := RunState.committed_of_nil rfl fun q => Nat.le_refl _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [crf, g0])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by simp [crf, g0] at h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [crf, g0]) fun _ _ => by simp [crf, g0]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  sharedClosed := GState.sharedClosed_of_ofList _

theorem atF (rd : ByteReader) : (crf (g0 rd)).At (csF rd) :=
  ⟨rfl, rfl, rfl, fun _ => by simp [crf, csF], fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

theorem tokF (rd : ByteReader) : (crf (g0 rd)).g.TokensOK := by
  refine ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun b hb => ?_⟩
  simp [crf, g0, Vf, AllocView.ofHeap] at hb

theorem writesF : ∃ rd rd', Vf.WF A rd ∧ MarkWrites [0x100] markMtRc Vf rd Vf1 rd' ∧ Vf1.WF A rd' := by
  obtain ⟨rd, hV⟩ := wfF
  obtain ⟨rd', hw⟩ := markWrites_exists Vf rd markMtRc (M := [0x100]) (by decide)
  have hV' : Vf1.WF A rd' := hV.markWrites (by simp [LeanHeap.Live, of_at])
    (fun c hc o ho => by
      simp only [List.mem_singleton] at hc; subst hc; rw [of_at] at ho; cases ho; unfold RcRange; decide) hw
  exact ⟨rd, rd', hV, hw, hV'⟩

/-! ## The spilling mark, returning -/

/-- **The call's start, iteration (its request met), 17 skips and finish
are a mark segment whose requests are `[256]`.** -/
theorem segmentF : ∃ rd rd', MarkSegment A [] Q Q (fun _ => 0) 0x100 [256] (crf (g0 rd)) (crf (gend rd')) ∧
    Vf.WF A rd ∧ Vf1.WF A rd' := by
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  have h01 := walkF (startF hV) rfl (fun r hr _ => by
      simp only [g0, g1, List.nil_append, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [g1, r0])
  have h12 := walkF (markF hV hw) rfl (fun r hr _ => by
      simp only [g1, gk, g0, List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [gk, rk, r0])
  have h23 := walkF (finishF hV') rfl (fun r hr _ => by
      simp only [gk, gend, List.append_nil, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [gend])
  obtain ⟨c, p, hsk⟩ := skipsF rd' 17
  refine ⟨rd, rd', ⟨GState.callIdle_nil rfl, GState.callIdle_nil rfl, .inr ⟨_, _, _, _, _, _, _, _, h01,
    busy_g1 rd, ⟨r0, List.mem_singleton_self _, rfl, rfl⟩, .own ⟨h12, busy_gk rd' 17⟩ hsk, h23,
    fun r hr _ => ?_⟩⟩, hV, hV'⟩
  simp only [crf, gk, List.mem_singleton] at hr
  subst hr
  exact tf1_reqs

/-- **The spilling segment is the contract's mark event** (`IRun.mark`
at `reqs = [256]`, `MarkSegment.iRun_of_laid`: the root's `MarkMtPre`
the segment's start's, the scalar premise the layout's). -/
theorem iRunF {E : RuntimeEnv A} : ∃ rd rd',
    IRun E (fun _ => False) (csF rd) [.mark 0x100 [256] Vf1 rd'] ((csF rd).withView Vf1 rd') ∧
    MarkSegment A [] Q Q (fun _ => 0) 0x100 [256] (crf (g0 rd)) (crf (gend rd')) ∧ Vf.WF A rd := by
  obtain ⟨rd, rd', hS, hV, -⟩ := segmentF
  exact ⟨rd, rd', hS.iRun_of_laid (fun _ h => h) (fun _ h h' => absurd h h') (discF rd)
    (RunState.Laid.of_laid hV.laid) (atF rd) (.inr (show 0 < heldF 0x100 by decide)) (.nil _), hS, hV⟩

/-- **A spilling mark lifts end to end** (`ILifts.run`): from the entry,
in the discipline, laid out, a call whose observation is the mark
`[mark 0x100 [256] ..]` runs as the call's own steps and the other
threads', ending at the marked root, at its call state with the view the
mark leaves. -/
example {E : RuntimeEnv A} : ∃ rd rd' c p τ,
    GRun (OwnStepM A [] Q Q (fun _ => 0)) (OtherStep A [] Q (fun _ => 0)) c p (crf (g0 rd)) τ ∧
    τ.At ((csF rd).withView Vf1 rd') ∧ τ.g.V.heap 0x100 = some ofm := by
  obtain ⟨rd, rd', hI, hS, hV⟩ := iRunF (E := E)
  obtain ⟨c, p, τ, hr, hτ, hF⟩ := ILifts.run (Fin := fun τ _ => τ.g.V.heap 0x100 = some ofm)
    (G := fun _ => False) (fun _ h => h) (fun _ _ h => absurd ‹_› h) hI
    ⟨GState.callIdle_nil rfl, .inr fun _ _ _ _ h => h, fun τ _ hV _ _ _ _ => by
      show τ.g.V.heap 0x100 = some ofm; rw [hV]; decide⟩
    ⟨_, hS, rfl, rfl, fun _ _ _ => trivial⟩ (atF rd) (discF rd) (RunState.Laid.of_laid hV.laid) (tokF rd)
  exact ⟨rd, rd', c, p, τ, hr, hτ, hF⟩

/-! ## The spilling mark, failing -/

/-- **The call's start and the refused request are a failing mark
segment**, prior `[]`, `n = 256`, and its end is the contract's
`markFailed` (`MarkFailSegment.permitted_of_laid`): the root marked, its count
word written, nothing else of it changed. -/
example {P : CallPolicy} : ∃ rd rd',
    MarkFailSegment A [] Q Q (fun _ => 0) 0x100 [] 256 (crf (g0 rd)) (gfail rd') ∧
    ICallEnd.Permitted A P (csF rd) (.markFailed 0x100 [] 256 Vf1 rd') := by
  obtain ⟨rd, rd', hV, hw, -⟩ := writesF
  have h01 := walkF (startF hV) rfl (fun r hr _ => by
      simp only [g0, g1, List.nil_append, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [g1, r0])
  have hS : MarkFailSegment A [] Q Q (fun _ => 0) 0x100 [] 256 (crf (g0 rd)) (gfail rd') :=
    ⟨GState.callIdle_nil rfl, _, _, _, _, _, _, h01, busy_g1 rd, ⟨r0, List.mem_singleton_self _, rfl, rfl⟩,
      .done _, failF hV hw, rfail, List.mem_singleton_self _, rfl, rfl, by decide⟩
  exact ⟨rd, rd', hS, hS.permitted_of_laid (fun _ h => h) (fun _ h h' => absurd h h') (discF rd)
    (RunState.Laid.of_laid hV.laid) (atF rd) (.inr (show 0 < heldF 0x100 by decide))⟩

/-- **The failure is no own step of the call's**: an own walk step asks
the call's records unfailed (`OwnStepM.walk`'s `calls`), and every other
own step asks the call idle. -/
example {rd rd' : ByteReader} {c p : Nat → Nat} :
    ¬ OwnStep A [] Q (fun _ => 0) c p (crf (g1 rd)) (crf (gfail rd')) := fun h => by
  cases h with
  | walk _ _ calls =>
    exact absurd (calls rfail (List.mem_append_right _ (List.mem_singleton_self _)) rfl).1 (by decide)
  | prim _ _ _ _ _ _ _ idle => exact busy_g1 rd idle
  | alloc _ _ _ _ _ _ _ _ _ idle _ => exact busy_g1 rd idle
  | update _ _ _ _ _ _ _ idle => exact busy_g1 rd idle
  | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idle _ => exact busy_g1 rd idle
  | refx hr => exact busy_g1 rd hr.idle

/-! ## A second request refused after the first, a child left unmarked -/

/-- The root: 33 object fields, 32 boxed scalars and its child. -/
def of2 : Obj := (⟨1, 272, 33, 0⟩, .ctor (List.replicate 32 1 ++ [0x400]) [])

/-- The child: unshared, its one reference the root's field. -/
def oc2 : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def lf2 : List (Nat × Obj) := [(0x100, of2), (0x400, oc2)]

def Vf2 : AllocView := .ofHeap (.ofList lf2)

theorem of2_at : Vf2.heap 0x100 = some of2 := rfl

theorem wfF2 : ∃ rd, Vf2.WF A rd := by
  obtain ⟨rd, hE, hW⟩ := HeapListOK.encodes_within (A := A) (l := lf2) (by simp [lf2]) (by decide)
  exact ⟨rd, hE, List.nodup_nil, by simp [Vf2, AllocView.ofHeap], by simp [Vf2, AllocView.ofHeap],
    by simp [Vf2, AllocView.ofHeap], hW⟩

theorem preF2 : MarkMtPre 0x100 Vf2 := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := lf2) ho
  simp only [lf2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [of2, oc2]

/-- The `MarkSet`: the root and the child. -/
theorem markSetF2 : MarkSet isUnshared Vf2.heap 0x100 [0x100, 0x400] := by
  have h := markSet_of_check (P := isUnshared) (H := Vf2.heap) (r := 0x100) (fuel := 2) (by decide)
  rwa [show markClosure isUnshared Vf2.heap 2 (markStart isUnshared Vf2.heap 0x100) = [0x100, 0x400] by
    decide] at h

theorem supportF2 : Support Vf2.heap [0x100, 0x400] :=
  ⟨by decide, fun a ha => lookup_isSome_mem (l := lf2) ha⟩

def r02 : Marking := ⟨0x100, [0x100, 0x400], [0x100], markWorklistInline, [], [], false, heldF, true, none⟩

/-- The walk after the iteration that marks the root, both requests met. -/
def tf2 : MarkWalk := of2.2.markPushList.foldl MarkWalk.push
  ⟨Vf2.heap.setRc 0x100 (markMtRc of2.1.rc), [], r02.cap, r02.reqs, r02.done ++ [0x100]⟩

/-- **The iteration makes two requests, 256 and 512 bytes.** -/
theorem tf2_reqs : tf2.reqs = [256, 512] := by decide

theorem tf2_done : tf2.done = [0x100] := by decide

/-- The record the refusal of the second request leaves: both requests. -/
def rfail2 : Marking :=
  { r02 with todo := [], cap := 0, reqs := tf2.reqs.take 2, done := tf2.done, failed := true }

def L₂ : List InFlight := [] ++ markResetLedger Vf2.heap [0x100, 0x400] heldF [] [0x100]

def Vf21 : AllocView := { Vf2 with heap := Vf2.heap.markRc [0x100] markMtRc }

def g02 (rd : ByteReader) : GState := ⟨Vf2, rd, heldF, [], [], [], [], [], [], []⟩

def g12 (rd : ByteReader) : GState := { g02 rd with marks := [r02] }

def gfail2 (rd' : ByteReader) : GState := ⟨Vf21, rd', heldF, L₂, [], [], [], [], [rfail2], []⟩

def csF2 (rd : ByteReader) : CallState := ⟨Vf2, rd, heldF, [], []⟩

theorem startF2 {rd : ByteReader} (hV : Vf2.WF A rd) : MarkSplit A Q (g02 rd) (g12 rd) := by
  have hpriv : ∀ x, ¬ (g12 rd).UnparkedReach x := fun x => not_reach fun r hr => by
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp [GState.allParked, g12, g02, r02] at h
    · have h1 := mem_of_lookup (l := lf2) ho
      simp only [lf2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide)
  exact .start (parked := heldF) (byCall := true) of2_at (by decide) (show 0 < heldF 0x100 by decide)
    markSetF2 preF2
    (fun x hx => ⟨id, List.not_mem_nil, GState.not_reserved_nil rfl x, hpriv x,
      not_reach fun _ h => List.not_mem_nil h⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (hV.countWordAt of2_at) rfl

theorem failF2 {rd rd' : ByteReader} (hV : Vf2.WF A rd)
    (hw : MarkWrites [0x100] markMtRc Vf2 rd Vf21 rd') : MarkSplit A Q (g12 rd) (gfail2 rd') := by
  have hst : MarkStep isUnshared markMtRc (r02.walk (g12 rd).V.heap) tf2 :=
    .mark (x := 0x100) (rest := []) (o := of2) rfl (by decide) of2_at (by decide)
  have hy : ∀ y ∈ tf2.done.drop r02.done.length, y ∈ r02.res ∧ ¬ Q y ∧ ∀ o, (g12 rd).V.heap y = some o →
      ObjAt A (g12 rd).rd y o ∧ ∀ z, (g12 rd).L.count (.stale y z) = 0 := fun y hy => by
    rw [tf2_done] at hy
    have e : y = 0x100 := by simpa [r02] using hy
    subst e
    exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩
  exact .fail (i := 0) (k := 2) rfl rfl rfl hst ⟨by decide, by decide⟩
    (fun _ => ⟨List.not_mem_nil, hV.countWordAt of2_at⟩) hy supportF2 hw rfl rfl rfl rfl rfl rfl rfl rfl

/-- The second fixture's entry state is one of the discipline. -/
theorem discF2 (rd : ByteReader) : Discipline Q (fun _ => 0) (crf (g02 rd)) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv Vf2 heldF [] [] from
    ⟨globalCount_of_check (l := lf2) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => Nat.le_refl _
  committed := RunState.committed_of_nil rfl fun q => Nat.le_refl _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [crf, g02])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by simp [crf, g02] at h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [crf, g02]) fun _ _ => by simp [crf, g02]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  sharedClosed := GState.sharedClosed_of_ofList _

/-- **The second request refused after the first granted is a failing
segment** with `prior = [256]`, `n = 512`, and its end is the contract's
`markFailed`: the root marked; the child, reserved by the record and
not marked, keeps its entry and bytes (`MarkFailRet`'s last clause). -/
example {P : CallPolicy} : ∃ rd rd',
    MarkFailSegment A [] Q Q (fun _ => 0) 0x100 [256] 512 (crf (g02 rd)) (gfail2 rd') ∧
    ICallEnd.Permitted A P (csF2 rd) (.markFailed 0x100 [256] 512 Vf21 rd') ∧
    0x400 ∈ r02.res ∧ 0x400 ∉ rfail2.done := by
  obtain ⟨rd, hV⟩ := wfF2
  obtain ⟨rd', hw⟩ := markWrites_exists Vf2 rd markMtRc (M := [0x100]) (by decide)
  have h01 := walkF (startF2 hV) rfl (fun r hr _ => by
      simp only [g02, g12, List.nil_append, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [g12, r02])
  have hb : ¬ (crf (g12 rd)).g.CallIdle := fun h =>
    absurd (h r02 (List.mem_singleton_self _)) (by simp [r02])
  have hS : MarkFailSegment A [] Q Q (fun _ => 0) 0x100 [256] 512 (crf (g02 rd)) (gfail2 rd') :=
    ⟨GState.callIdle_nil rfl, _, _, _, _, _, _, h01, hb, ⟨r02, List.mem_singleton_self _, rfl, rfl⟩,
      .done _, failF2 hV hw, rfail2, List.mem_singleton_self _, rfl, rfl, by decide⟩
  have hA : (crf (g02 rd)).At (csF2 rd) :=
    ⟨rfl, rfl, rfl, fun _ => by simp [crf, csF2], fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
  exact ⟨rd, rd', hS, hS.permitted_of_laid (fun _ h => h) (fun _ h h' => absurd h h') (discF2 rd)
    (RunState.Laid.of_laid hV.laid) hA (.inr (show 0 < heldF 0x100 by decide)), by decide, by decide⟩

end LeanObjectModelTests.MarkSpill
