/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.DelRecord
import LeanObjectModelTests.OwnDelSeq

/-!
# Tests for `DelPhase`: the cut invariant along an interleaved run

`DelRecord`'s interleaved `SeqRD` run (`prefixP`): from the call's open
release of the shared root `R` at `-1` (`m₀`), the split start, the skips
at the persistent and the frozen child, the test opening the record at
the child `0xC0`, then another thread's drop of the child.
- **The opening cut** (`disc₀`, `relOpen₀`, `cut₀`): the discipline at
  `m₀`, the release record parking the root's one reference; the opening
  facts (`RelOpen`); the layout, from the view's well-formedness.
- **Reached at the end** (`cut_p₅`): `SeqRD.phase` carries the cut
  invariant (`PhaseCut`) through the call's four own deletion edges and
  the other thread's step to the cut with the record open. Each base
  edge's layout obligations (`OwnLayOb`) hold at every cut of the run
  (`ob_trP`), as no state allocates and no writer is in flight. From it:
  the record invariant (`recordJ_p₅'`, `PhaseCut.recordJ`), the run's
  reach public (`pub_p₅`) and its bytes (`bytes_p₅`).
- **A child queued** (`cut_m₉`): `DelRecord`'s run on through the split
  increment and the call's commit (`prefixQ₃`), then the call's test of
  the last child at `-2`, another thread's drop of it to `-1` (an
  `OtherStepT` step at a `keep` edit, `envDropL`, `edgeL`) and the
  exhausting add (`finalMT`), which queues the child (`runL`).
  `SeqRD.phase` carries the cut invariant there; the run's bytes
  (`bytes_m₉`) then cover a nonempty worklist: the queued child's bytes
  from its first slot, its top header bytes and its null link
  (`LinkChain`). Before the add, with the record on the child open, the
  run's reach, the child at the active slot, is public (`pub_m₈`); with
  the child queued the run reaches nothing, the queued box having no
  field (reach through a queued object's field is `DelPhaseQueue`'s).
- **The byte handoff across the pop** (`cut_m₁₀`, `cut_m₁₁`): the run on
  through the root's free and the queued child's pop (`tlPop`; the whole
  run `runPop`), the cut invariant carried from `cut_m₉`. Before the pop
  the run's bytes are the queued child's and its null link, which the pop
  reads (`bytes_m₁₀`); after it, the popped child's from its first slot,
  now the active object (`bytes_m₁₁`). With the link naming another
  object the state before the pop has no `RunBytes` (`no_bytes_badLink`).
- **Reach through a queued object's field** (`DelPhaseQueue`): from the
  call's open release of a root at `-1` whose one field is `B`, at `-1`,
  whose one field is `C`, shared with another thread's reference
  (`cutQ₀`), the call's start, its test at `B` and the exhausting add,
  which queues `B` with its field still to visit (`runQ`, a `SeqRD` run).
  `SeqRD.phase` carries the cut invariant there (`cutQ₃`), whose
  `RunPublic` makes `C`, reached through `B`'s field (`reachC`,
  `RunReach.queued`), public (`pubQ`, `pubC`); with `C` single-threaded
  the same run has no public reach (`no_pub_unsharedQ`).
- **The drop's domain at the open release** (`pre₀`): at the run's
  opening cut, `PhaseCut.release_dropPreGlobal` gives the drop of the
  record's reference to the root in its domain (`DropPreGlobal`), every
  object allocator-backed (`backedM`), packability from the cut
  (`PhaseCut.exhausts_packable`), no object a task (`notTaskM`).
- **The same along a run to the open release** (`DelPhaseEntry.preE`):
  `OwnDelSeq`'s run from entry, idle (`DelPhaseEntry.cutE₀`,
  `PhaseCut.of_idle`), the call's test of `Y` at `-1` (`OwnRel.check`,
  the opening facts from it), then another thread's start and free of `X`
  at the release phase; `SeqRD.release_dropPreGlobal` gives the drop of
  the record's reference to `Y` in its domain at the cut after the free,
  allocator backing kept along the other thread's edges
  (`DelPhaseEntry.keptE`), packability from the cut `SeqRD.phase` reaches
  there (`DelPhaseEntry.cutE₃`).
- **Packability where the drop exhausts a child** (`DelPhaseExhaust`):
  at an open release of a root at `-1` whose one field is a child at `-1`
  with no other reference (`cutK`), `PhaseCut.release_dropPreGlobal_top`
  gives the drop's domain (`preK`), and the drop exhausts the child
  (`exhChild`), so the domain's packability is used at a non-root
  object (`packChild`). In `pre₀` and `DelPhaseEntry.preE` the drop
  exhausts no object but the root.
- **Counterparts, where the facts do work**: the opening facts fail at
  the same cut (`no_relOpen_p₅`: the record is consumed), so no cut
  invariant holds there at the open release's phase (`no_cut_rel_p₅`);
  and `RunPublic` fails on the same run with the child single-threaded
  (`no_pub_unshared`); with the record consumed no drop of a reference
  to the root is in its domain (`no_pre_m₁`); and no cut at the open
  release has a single-threaded record target (`no_relOpen_unshared`);
  nor one with the call's get window open (`no_relOpen_win`, GETWIN-2).
- **The window frame** (GETWIN-2): #247's `DelStep.disc` and
  `OtherStepP.cut` read without the window token's frame are false here
  (`delStep_disc_needs_hcw`, `otherStepP_cut_needs_win`).
-/

namespace LeanObjectModelTests.DelPhase

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun
open LeanObjectModelTests.DelRecord

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The opening cut -/

/-- The release record parks the root's one reference. -/
theorem pendHeld₀ (rd : ByteReader) (q : Nat) : (σ (m₀ rd)).g.pendHeld q = single 0x400 q := by
  show single 0x400 q + 0 = single 0x400 q; rfl

theorem committed₀ (rd : ByteReader) (q : Nat) :
    (σ (m₀ rd)).mine q + (fun _ => 0) q + (σ (m₀ rd)).g.markHeld q + (σ (m₀ rd)).g.pendHeld q +
      (σ (m₀ rd)).g.L.count (.incPending q) ≤ (σ (m₀ rd)).g.held q := by
  rw [GState.markHeld_nil rfl, pendHeld₀]
  show 0 + 0 + 0 + single 0x400 q + 0 ≤ heldOf ((0x400, 1) :: hA) q
  by_cases h : q = 0x400
  · subst h; decide
  · simp [single, h]

/-- **The discipline at the opening cut**: the root at `-1`, its one
reference parked in the call's release record, the children the other
threads'. -/
theorem disc₀ (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (σ (m₀ rd)) where
  noCallLoan _ h := by simp only [σ, m₀, List.mem_singleton] at h; subst h; rfl
  inv := inv₀ rd
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := committed₀ rd
  pendWF := ⟨fun a => by simp [σ, m₀, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [σ, m₀, List.mem_singleton] at h; subst h; show tid < threadBound; decide,
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [σ, m₀] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lM (-1) SD1 (-2))
  threadLocal := (RunState.threadLocal_of_ofList (s := σ (m₀ fun _ => none)) (hf := fun _ => 0)
    (lM (-1) SD1 (-2))).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σ, m₀])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [σ, m₀]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The opening facts** at the call's open release of the root
(`RelOpen`): its one record, no deletion or marking of the call's, no
test, no writer. -/
theorem relOpen₀ (rd : ByteReader) : RelOpen tid 0x400 [] (σ (m₀ rd)) where
  recs b := by
    by_cases h : b = 0x400
    · subst h; simp [σ, m₀]
    · simp [σ, m₀, h, Ne.symm h]
  noDel _ := rfl
  noMark _ := rfl
  noCheck _ := by simp [σ, m₀]
  idle := GState.callIdle_nil rfl
  idx := rfl
  bound := by decide
  shared := ⟨R (-1), rfl, by decide⟩
  noWin := rfl

theorem tokens₀ (rd : ByteReader) : (σ (m₀ rd)).g.TokensOK :=
  ⟨List.nodup_nil, by simp [σ, m₀], by simp [σ, m₀], by simp [σ, m₀, Va, VM]⟩

/-- **The cut invariant at the opening cut**, no array exempt. -/
theorem cut₀ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] []
      (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) :=
  ⟨(DisciplineS.iff_nil rfl).mpr (disc₀ rd), RunState.LaidE.nil_iff.mpr (RunState.Laid.of_laid hV.laid),
    (fun _ h => nomatch h), tokens₀ rd, relOpen₀ rd⟩

/-! ## The cut invariant at the end of the run -/

/-- Every state of the run has the view's five objects, and no writer in
flight. -/
theorem cuts_trP (rd : ByteReader) :
    ∀ u ∈ σ (m₀ rd) :: (trP rd).map RunStep.post,
      (∃ x y z, u.g.V = VM x y z) ∧ ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu
  simp only [trP, tr₄, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨_, _, _, rfl⟩, fun w => by simp [σ, m₀, m₁, m₂, m₃, m₄, p₅]⟩

/-- The five objects' views have the same addresses. -/
theorem HM_none {x y z x' y' z' : Int} {b : Nat} (h : HM x y z b = none) : HM x' y' z' b = none := by
  simp only [HM, LeanHeap.ofList, lM, List.lookup] at h ⊢
  split at h <;> simp_all <;> split at h <;> simp_all <;> split at h <;> simp_all <;>
    split at h <;> simp_all <;> split at h <;> simp_all

/-- **The layout obligations between two cuts with the five objects**
(`OwnLayOb`, no array exempt): no state allocates, and no writer is in
flight before. -/
theorem ob_VM {u u₁ : RunState}
    (hu : (∃ x y z, u.g.V = VM x y z) ∧ ∀ w, PendingOp.writer w ∉ u.g.pend)
    (hu₁ : ∃ x y z, u₁.g.V = VM x y z) : OwnLayOb A (fun _ => 0) [] [] u u₁ := by
  obtain ⟨⟨x, y, z, hH⟩, hw⟩ := hu
  obtain ⟨x', y', z', hH₁⟩ := hu₁
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w h => absurd h (hw w),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [hH] at h; rw [hH₁] at h₁
  rw [show (VM x' y' z').heap b = HM x' y' z' b from rfl,
    HM_none (show HM x y z b = none from h)] at h₁
  cases h₁

/-- **The layout obligations at every cut of the run** (`ob_VM`). -/
theorem ob_trP (rd : ByteReader) {u u₁ : RunState}
    (hu : u ∈ σ (m₀ rd) :: (trP rd).map RunStep.post)
    (hu₁ : u₁ ∈ σ (m₀ rd) :: (trP rd).map RunStep.post) : OwnLayOb A (fun _ => 0) [] [] u u₁ :=
  ob_VM (cuts_trP rd u hu) (cuts_trP rd u₁ hu₁).1

/-- **The cut invariant reached with the record open** (`SeqRD.phase`):
from the opening cut, through the call's split start, two skips and the
test, and the other thread's drop of the child. -/
theorem cut_p₅ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (GRunS.endW [] (σ (m₀ rd)) (trP rd)) (.del 0x400 0) (σ (p₅ rd)) :=
  SeqRD.phase (Ψ := []) (Q₀ := fun _ => False) (prefixP rd hV) (fun _ h => h) (fun _ h => h.elim)
    (fun _ => [])
    (fun pre post c p s₁ _ _ e _ => by
      have h₁ := RunStep.last_mem_cuts (σ (m₀ rd)) pre (⟨true, c, p, s₁⟩ :: post)
      rw [← e] at h₁
      have h₂ : s₁ ∈ σ (m₀ rd) :: (trP rd).map RunStep.post :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨true, c, p, s₁⟩, by rw [e]; simp, rfl⟩)
      exact ob_trP rd h₁ h₂)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cut₀ hV)

/-- The record invariant at that cut, from the cut invariant
(`PhaseCut.recordJ`). -/
theorem recordJ_p₅' {rd : ByteReader} (hV : Va.WF A rd) : RecordJ tid (.del 0x400 0) (p₅ rd) :=
  (cut_p₅ hV).recordJ

/-- **The run's reach is public at that cut** (`RunPublic`). -/
theorem pub_p₅ {rd : ByteReader} (hV : Va.WF A rd) :
    RunPublic (p₅ rd) ⟨some (0x400, 2), [], some (tid, 0xC0)⟩ := by
  obtain ⟨-, -, -, -, -, -, r, hr, hpub, -⟩ := cut_p₅ hV
  cases hr
  exact hpub

/-- **The bytes the run reads at that cut** (`RunBytes`). -/
theorem bytes_p₅ {rd : ByteReader} (hV : Va.WF A rd) :
    RunBytes (p₅ rd) ⟨some (0x400, 2), [], some (tid, 0xC0)⟩ := by
  obtain ⟨-, -, -, -, -, -, r, hr, -, hB⟩ := cut_p₅ hV
  cases hr
  exact hB

/-- The facts are about the run's real reach: the child at the active
slot is reached. -/
example (rd : ByteReader) : RunReach (p₅ rd) ⟨some (0x400, 2), [], some (tid, 0xC0)⟩ 0xC0 :=
  .slot (o := R (-1)) (j := 2) rfl rfl (Nat.le_refl _) rfl

/-! ## The run on to the exhausting add: a queued child -/

theorem single_le_hB (q : Nat) : single 0x100 q ≤ heldOf hB q := by
  by_cases h : q = 0x100
  · subst h; decide
  · simp [single, h]

theorem held_dropL (q : Nat) : heldOf hC q = heldOf hB q + (fun _ => 0) q - single 0x100 q := by
  by_cases h : q = 0x100
  · subst h; decide
  · have hb : (q == 0x100) = false := beq_false_of_ne h
    simp [heldOf, hB, hC, List.lookup, single, h, hb]

/-- A move of the last child's count changes its heap entry alone. -/
theorem heapM_ne_100 (r : Int) {x : Nat} (e : x ≠ 0x100) : (VM (-1) SD1 r).heap x = Va.heap x := by
  show HM (-1) SD1 r x = HM (-1) SD1 (-2) x
  rw [← setRc_3 (-1) SD1 (-2) r]; simp [LeanHeap.setRc, e]

/-- Every object but the last child is apart from its count word. -/
theorem apart_100 : ∀ z o, Va.heap z = some o → z ≠ 0x100 → 0x100 + 4 ≤ z ∨ z + o.extent ≤ 0x100 := by
  intro z o hz e
  have key : ∀ p ∈ lM (-1) SD1 (-2), p.1 ≠ 0x100 → 0x100 + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0x100 := by
    decide
  exact key (z, o) (mem_of_lookup hz) e

/-- A move of the last child's count, its word rewritten, changes that
child alone. -/
theorem changed_100 {g g' : GState} {r : Int} (hV : g.V = Va) (hV' : g'.V = VM (-1) SD1 r)
    (hrd : g'.rd = wr g.rd 0x100 (rcBytes r)) {x : Nat} (hx : g.Changed g' x) : x = 0x100 := by
  rcases hx with hne | hb
  · exact Classical.byContradiction fun e => hne (by rw [hV, hV']; exact heapM_ne_100 r e)
  · exact hb.eq_of_writes (by rw [hrd]; exact wr_rc _ _ _) (by rw [hV]; exact apart_100)

/-- A move of the last child's count keeps every body. -/
theorem heapM_back_100 {g g' : GState} {r : Int} (hV : g.V = Va) (hV' : g'.V = VM (-1) SD1 r)
    {x : Nat} {o' : Obj} (hx : g'.V.heap x = some o') : ∃ o, g.V.heap x = some o ∧ o'.2 = o.2 := by
  rw [hV'] at hx; rw [hV]
  by_cases e : x = 0x100
  · subst e
    have h₀ : (VM (-1) SD1 r).heap 0x100 = some (box r) := rfl
    rw [h₀] at hx; cases hx
    exact ⟨box (-2), rfl, rfl⟩
  · rw [heapM_ne_100 r e] at hx; exact ⟨o', hx, rfl⟩

/-- The last child is the other threads' at the test of it. -/
theorem acc_m₇ (rd : ByteReader) :
    OtherAccessible (fun _ => 0) (σ (m₇ rd)) 0x100 ∧
      OtherStableReach (fun _ => 0) (σ (m₇ rd)) 0x100 := by
  have h : (σ (m₇ rd)).mine 0x100 + (fun _ => 0) 0x100 + (σ (m₇ rd)).g.parkedHeld 0x100 +
      (σ (m₇ rd)).g.L.count (.incPending 0x100) < (σ (m₇ rd)).g.held 0x100 := by
    have h1 : (σ (m₇ rd)).g.parkedHeld 0x100 = 0 := by
      simp [σ, m₇, GState.parkedHeld, GState.markHeld_nil, GState.pendHeld]
    have h2 : (σ (m₇ rd)).g.L.count (.incPending 0x100) = 0 :=
      List.count_eq_zero.mpr (by simp [σ, m₇, L₃, L₂])
    rw [h1, h2]; show 0 + 0 + 0 + 0 < heldOf hB 0x100; decide
  exact ⟨.root (.inl h), .root (.inl h)⟩

/-- After the other thread's drop of the last child: the global
invariant. -/
theorem invL (rd : ByteReader) : (m₈ rd).Inv :=
  ⟨globalCount_of_check (l := lM (-1) SD1 (-1)) (hl := hC) (L := L₃) (D := [0x400]) (by mdec),
    fun c hc => by
      simp only [m₈, List.mem_singleton] at hc; subst hc; exact ⟨40, List.mem_cons_self⟩⟩

section Queued
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

/-- **Another thread drops the last child**, the record open:
`PrimX.decRefLive` at `-2`, to `-1`. -/
theorem dropStepL {Ψ : RetPolicy} {Q P : Nat → Prop} :
    EnvStepX A Ψ Q P (fun _ => 0) (single 0x100) (fun _ => 0) (m₇ rd) (m₈ rd) := by
  have hD : DecRefLive 0x100 Va (rd₃ rd) (.ok (Vd, rd₄ rd)) :=
    ⟨box (-2), -1, rfl, by decide, rcUpd (o := box (-2)) rfl rfl
      (by show VM (-1) SD1 (-1) = (⟨(HM (-1) SD1 (-2)).setRc 0x100 (-1), [], blocksM⟩ : AllocView)
          rw [setRc_3]; rfl)⟩
  have hp := PrimX.decRefLive (A := A) (s := m₇ rd) (a := 0x100) (o := box (-2)) (rc' := -1)
    (show 1 ≤ heldOf hB 0x100 by decide) rfl (by decide) (cwM ((hW₃ hV).countWordAt rfl) (by decide)) hD
  have hL : ((m₇ rd).L ++ if (rawCount (box (-2)).1.rc).isSome ∧ (-1 : Int) = (box (-2)).1.rc then
      [InFlight.skippedDrop 0x100] else []) = L₃ := by
    show L₃ ++ _ = L₃; decide
  rw [hL] at hp
  exact .prim ⟨hp, funext held_dropL, rfl, invL rd, rfl, rfl, rfl, rfl, rfl⟩

/-- **The drop as another thread's step** (`OtherStepT`), as `DelRecord`'s
`envDrop`. -/
theorem envDropL {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop} :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x100) (fun _ => 0) (σ (m₇ rd)) (σ (m₈ rd)) where
  step := dropStepL hV
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  notCall q := by
    rw [GState.markHeld_nil rfl]
    have := single_le_hB q
    show single 0x100 q + 0 + 0 + 0 ≤ heldOf hB q
    omega
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : (σ (m₈ rd)).g.pendHeld q = 0 := by simp [σ, m₈, GState.pendHeld]
    have h2 : (σ (m₈ rd)).g.winHeld q = 0 := by simp [σ, m₈, GState.winHeld]
    have h2' : (σ (m₇ rd)).g.winHeld q = 0 := by simp [σ, m₇, GState.winHeld]
    have h3 : (σ (m₇ rd)).g.L.count (.incPending q) = 0 :=
      List.count_eq_zero.mpr (by simp [σ, m₇, L₃, L₂])
    have h3' : (σ (m₈ rd)).g.L.count (.incPending q) = 0 :=
      List.count_eq_zero.mpr (by simp [σ, m₈, L₃, L₂])
    rw [h1, h2, h2', h3, h3']
    have := single_le_hB q
    show single 0x100 q + 0 + 0 + 0 + 0 + 0 ≤ heldOf hB q + min (0 + (0 - 0)) (0 - 0)
    omega
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · obtain rfl := changed_100 (r := -1) rfl rfl rfl hx
      exact .inr (.inl (acc_m₇ rd).1)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    obtain ⟨o, ho, hb⟩ :=
      heapM_back_100 (g := (σ (m₇ rd)).g) (g' := (σ (m₈ rd)).g) (r := -1) rfl rfl hx
    rw [ho] at hlt
    simp [hb] at hlt
  notHeld _ _ _ _ _ := rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    obtain ⟨o₁, h₁, hb⟩ :=
      heapM_back_100 (g := (σ (m₇ rd)).g) (g' := (σ (m₈ rd)).g) (r := -1) rfl rfl ho'
    rw [ho] at h₁; cases h₁
    rw [hb] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, σ, m₇] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := by simp [σ, m₇, m₈] at h

end Queued

/-- The drop is a `keep` edit, the cursor kept at `0`. -/
theorem edgeL (rd : ByteReader) :
    EnvE_RDAt tid .keep (.del 0x400 0) (σ (m₇ rd)) (σ (m₈ rd)) (.del 0x400 0) :=
  ⟨0x400, 0, 0, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The call's test of the last child, the other thread's drop of it, and
the call's exhausting add. -/
def stCheckL (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₇ rd)⟩
def stDropL (rd : ByteReader) : RunStep := ⟨false, single 0x100, fun _ => 0, σ (m₈ rd)⟩
def stFinalL (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₉ rd)⟩

/-- The trace: `DelRecord`'s run to the call's commit, then the test of the
last child, the other thread's drop and the exhausting add. -/
def trL (rd : ByteReader) : List RunStep :=
  tr₄ rd ++ [stChk rd, stLand rd, stCommit rd, stCheckL rd, stDropL rd, stFinalL rd]

section RunL
variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- The call's commit, its test of the last child and the other thread's
drop of it, then any `SeqRD` run from that cut. -/
theorem tlDrop {rd : ByteReader} (hV : Va.WF A rd) {tl : List RunStep} {φₑ : PhaseRD}
    (h : SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₈ rd)) tl φₑ) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₅ rd))
      (stCommit rd :: stCheckL rd :: stDropL rd :: tl) φₑ :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (commitS hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₅] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₅] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₅] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkL hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₆] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₆] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₆] at hw) <|
  .env (envDropL hV) (.inr ⟨_, edgeL rd⟩) h

/-- Then the exhausting add (`finalMT`, the child queued). -/
theorem tlFinal {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₅ rd))
      [stCommit rd, stCheckL rd, stDropL rd, stFinalL rd] (.del 0x400 0) :=
  tlDrop hV <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (finalL hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₈] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₈] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₈] at hw) (.done _ _ _)

/-- **The run to the other thread's drop of the last child** (`SeqRD`),
the record on it open. -/
theorem runL₈ (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd))
      (tr₄ rd ++ [stChk rd, stLand rd, stCommit rd, stCheckL rd, stDropL rd]) (.del 0x400 0) :=
  ownTo₄ hV (tlChk hV (tlLand hV (tlDrop hV (.done _ _ _))))

/-- **The run on to the exhausting add** (`SeqRD`): from the call's open
release of `R`, through the split increment and the commit, the test of
the last child at `-2`, another thread's drop of it to `-1`, and the add
exhausting it (`finalMT`), queued on the call's worklist. -/
theorem runL (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) (trL rd)
      (.del 0x400 0) :=
  ownTo₄ hV (tlChk hV (tlLand hV (tlFinal hV)))

end RunL

/-- Every state of that run has the view's five objects, and no writer in
flight. -/
theorem cuts_trL (rd : ByteReader) :
    ∀ u ∈ σ (m₀ rd) :: (trL rd).map RunStep.post,
      (∃ x y z, u.g.V = VM x y z) ∧ ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu
  simp only [trL, tr₄, stChk, stLand, stCommit, stCheckL, stDropL, stFinalL, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨_, _, _, rfl⟩, fun w => by simp [σ, m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, q₁]⟩

/-- **The cut invariant with a child queued** (`SeqRD.phase`): at the cut
after the exhausting add, the call's run at `R`'s last slot done, the
child on its worklist. -/
theorem cut_m₉ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (GRunS.endW [] (σ (m₀ rd)) (trL rd)) (.del 0x400 0) (σ (m₉ rd)) :=
  SeqRD.phase (Ψ := []) (Q₀ := fun _ => False) (runL rd hV) (fun _ h => h) (fun _ h => h.elim)
    (fun _ => [])
    (fun pre post c p s₁ _ _ e _ => by
      have h₁ := RunStep.last_mem_cuts (σ (m₀ rd)) pre (⟨true, c, p, s₁⟩ :: post)
      rw [← e] at h₁
      have h₂ : s₁ ∈ σ (m₀ rd) :: (trL rd).map RunStep.post :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨true, c, p, s₁⟩, by rw [e]; simp, rfl⟩)
      exact ob_VM (cuts_trL rd _ h₁) (cuts_trL rd _ h₂).1)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cut₀ hV)

/-- **The bytes the run reads with a child queued** (`RunBytes`), the
worklist nonempty. -/
theorem bytes_m₉ {rd : ByteReader} (hV : Va.WF A rd) :
    RunBytes (m₉ rd) ⟨some (0x400, 4), [0x100], none⟩ := by
  obtain ⟨-, -, -, -, -, -, r, hr, -, hby⟩ := cut_m₉ hV
  cases hr
  exact hby

/-- The queued child's facts are there: its bytes from its first slot,
its top header bytes, and its link, null, the worklist's end. -/
example {rd : ByteReader} (hV : Va.WF A rd) :
    NodeBytes (m₉ rd).rd 0x100 (box (-1)) 0 ∧
      (∀ j < 2, ((m₉ rd).rd (0x100 + Layout.offOther + j)).isSome) ∧ LinkAt (m₉ rd).rd 0x100 0 :=
  ⟨((bytes_m₉ hV).2.1 0x100 List.mem_cons_self (box (-1)) rfl).1,
    ((bytes_m₉ hV).2.1 0x100 List.mem_cons_self (box (-1)) rfl).2, (bytes_m₉ hV).2.2.1⟩

/-- **The cut invariant before the exhausting add**: the prefix of `runL`
to the other thread's drop (`SeqRD.phase`). -/
theorem cut_m₈ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (GRunS.endW [] (σ (m₀ rd)) (tr₄ rd ++ [stChk rd, stLand rd, stCommit rd, stCheckL rd, stDropL rd]))
      (.del 0x400 0) (σ (m₈ rd)) :=
  SeqRD.phase (Ψ := []) (Q₀ := fun _ => False) (runL₈ rd hV) (fun _ h => h) (fun _ h => h.elim)
    (fun _ => [])
    (fun pre post c p s₁ _ _ e _ => by
      have e' : trL rd = pre ++ ⟨true, c, p, s₁⟩ :: (post ++ [stFinalL rd]) := by
        rw [show trL rd = (tr₄ rd ++ [stChk rd, stLand rd, stCommit rd, stCheckL rd, stDropL rd]) ++
          [stFinalL rd] by simp [trL], e]; simp
      have h₁ := RunStep.last_mem_cuts (σ (m₀ rd)) pre (⟨true, c, p, s₁⟩ :: (post ++ [stFinalL rd]))
      rw [← e'] at h₁
      have h₂ : s₁ ∈ σ (m₀ rd) :: (trL rd).map RunStep.post :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨true, c, p, s₁⟩, by rw [e']; simp, rfl⟩)
      exact ob_VM (cuts_trL rd _ h₁) (cuts_trL rd _ h₂).1)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cut₀ hV)

/-- **The run's reach is public with the last child's record open**
(`RunPublic`), at a cut where the run reaches that child through the
active slot (the example after). With the child queued (`cut_m₉`) the run
reaches nothing: the root's slots are done and the queued child, a box,
has no field (`DelPhaseQueue.pubQ` reaches through a queued object's
field). -/
theorem pub_m₈ {rd : ByteReader} (hV : Va.WF A rd) :
    RunPublic (m₈ rd) ⟨some (0x400, 3), [], some (tid, 0x100)⟩ := by
  obtain ⟨-, -, -, -, -, -, r, hr, hpub, -⟩ := cut_m₈ hV
  cases hr
  exact hpub

/-- The fact is about the run's real reach: the last child, at the active
slot, is reached, and so public. -/
example {rd : ByteReader} (hV : Va.WF A rd) :
    ∃ o, (m₈ rd).V.heap 0x100 = some o ∧ isUnshared o.1.rc = false :=
  (pub_m₈ hV 0x100 (.slot (o := R (-1)) (j := 3) rfl rfl (Nat.le_refl _) rfl)).1

/-! ## The byte handoff across the pop -/

/-- The root's free and the queued child's pop. -/
def stFreeR (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₁₀ rd)⟩
def stPopL (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₁₁ rd)⟩

section RunPop
variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- **The root freed, then the queued child popped** (`OwnDelLoop`), as
`SeqRD` steps from the cut with the child queued. -/
theorem tlPop {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₉ rd)) [stFreeR rd, stPopL rd]
      (.del 0x400 0) :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (freeR hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₉] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₉] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₉] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (popL hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₁₀] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁₀] at hw) (.done _ _ _)

/-- **The whole run through the pop** (`SeqRD`): `runL`, then the root's
free and the pop. -/
theorem runPop (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd))
      (trL rd ++ [stFreeR rd, stPopL rd]) (.del 0x400 0) :=
  GRunS.SeqOn.append_iff.mpr ⟨_, runL rd hV, tlPop hV⟩

end RunPop

/-- The free and the pop allocate nothing and have no writer in flight:
the layout obligations at each (`OwnLayOb`, no array exempt). -/
theorem ob_pop (rd : ByteReader) :
    ∀ (pre post : List RunStep) (c p : Nat → Nat) (s₁ : RunState),
      [stFreeR rd, stPopL rd] = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ (m₉ rd)) pre) s₁ := by
  intro pre post c p s₁ e
  have hsub : ∀ b o, Ve.heap b = some o → Vd.heap b = some o := fun b o h => by
    simp only [Ve, AllocView.freeObj, LeanHeap.erase] at h
    split at h
    · cases h
    · exact h
  rcases pre with _ | ⟨st₁, _ | ⟨st₂, pre⟩⟩
  · simp only [stFreeR, stPopL, List.nil_append, List.cons.injEq, RunStep.mk.injEq] at e
    obtain ⟨⟨-, -, -, rfl⟩, -⟩ := e
    refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w h => by simp [RunStep.last, σ, m₉] at h,
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    change Vd.heap b = none at h
    change Ve.heap b = some o at h₁
    rw [hsub b o h₁] at h; cases h
  · simp only [stFreeR, stPopL, List.cons_append, List.nil_append, List.cons.injEq,
      RunStep.mk.injEq] at e
    obtain ⟨rfl, ⟨-, -, -, rfl⟩, -⟩ := e
    refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w h => by simp [RunStep.last, σ, m₁₀] at h,
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    change Ve.heap b = none at h
    change Ve.heap b = some o at h₁
    rw [h] at h₁; cases h₁
  · simp [stFreeR, stPopL] at e

/-- **The cut invariant after the pop** (`SeqRD.phase` on the free and the
pop, from the cut with the child queued, `cut_m₉`). -/
theorem cut_m₁₁ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (GRunS.endW [] (σ (m₉ rd)) [stFreeR rd, stPopL rd]) (.del 0x400 0) (σ (m₁₁ rd)) :=
  SeqRD.phase (Ψ := []) (Q₀ := fun _ => False) (tlPop hV) (fun _ h => h) (fun _ h => h.elim)
    (fun _ => []) (fun pre post c p s₁ _ _ e _ => ob_pop rd pre post c p s₁ e)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cut_m₉ hV)

/-- And at the cut between, the root freed and the child still queued. -/
theorem cut_m₁₀ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (GRunS.endW [] (σ (m₉ rd)) [stFreeR rd]) (.del 0x400 0) (σ (m₁₀ rd)) :=
  SeqRD.phase (Ψ := []) (Q₀ := fun _ => False)
    (.own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl,
        loopM rfl rfl rfl (freeR hV) rfl rfl rfl rfl⟩)))
      (fun _ h => by simp [σ, m₉] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₉] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₉] at hw) (.done _ _ _))
    (fun _ h => h) (fun _ h => h.elim) (fun _ => [])
    (fun pre post c p s₁ _ _ e _ => ob_pop rd pre (post ++ [stPopL rd]) c p s₁
      (by rw [show [stFreeR rd, stPopL rd] = [stFreeR rd] ++ [stPopL rd] from rfl,
        show [stFreeR rd] = _ from e]; simp))
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cut_m₉ hV)

/-- **Before the pop** (`RunBytes`): the queued child's bytes from its
first slot, its top header bytes, and its link, null, which the pop reads. -/
theorem bytes_m₁₀ {rd : ByteReader} (hV : Va.WF A rd) :
    RunBytes (m₁₀ rd) ⟨none, [0x100], none⟩ := by
  obtain ⟨-, -, -, -, -, -, r, hr, -, hby⟩ := cut_m₁₀ hV
  cases hr
  exact hby

/-- **After the pop** (`RunBytes`): the popped child the active object at
its first slot, its bytes from there, the worklist empty. -/
theorem bytes_m₁₁ {rd : ByteReader} (hV : Va.WF A rd) :
    RunBytes (m₁₁ rd) ⟨some (0x100, 0), [], none⟩ := by
  obtain ⟨-, -, -, -, -, -, r, hr, -, hby⟩ := cut_m₁₁ hV
  cases hr
  exact hby

/-- The facts on both sides are there: before, the queued child's link
and its bytes; after, the active child's bytes from its first slot. -/
example {rd : ByteReader} (hV : Va.WF A rd) :
    LinkAt (m₁₀ rd).rd 0x100 0 ∧ NodeBytes (m₁₀ rd).rd 0x100 (box (-1)) 0 ∧
      NodeBytes (m₁₁ rd).rd 0x100 (box (-1)) 0 :=
  ⟨(bytes_m₁₀ hV).2.2.1, ((bytes_m₁₀ hV).2.1 0x100 List.mem_cons_self (box (-1)) rfl).1,
    (bytes_m₁₁ hV).1 0x100 0 (box (-1)) rfl rfl⟩

/-- **A corrupted handoff fails**: with the queued child's link naming
another object (`0x40`) instead of the worklist's end, the state before
the pop has no `RunBytes`. -/
theorem no_bytes_badLink (rd : ByteReader) :
    ¬ RunBytes { m₁₀ rd with rd := wr (rd₅ rd) 0x100 (leBytes 6 0x40) } ⟨none, [0x100], none⟩ := by
  intro h
  have h0 := h.2.2.1 0 (by decide)
  first | (simp [wr] at h0) | skip
  all_goals exact absurd h0 (by decide)

/-! ## The drop's domain at the open release -/

/-- Every object of the five-object views is allocator-backed: all are
constructors, each in its block. -/
theorem backedM {x y z : Int} {c : Nat} {o : Obj} (h : (VM x y z).heap c = some o) :
    AllocBacked (VM x y z) c o := by
  have hm := mem_of_lookup h
  simp only [lM, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨40, by simp [VM, blocksM]⟩
  all_goals exact ⟨16, by simp [VM, blocksM]⟩

/-- None of them is a task. -/
theorem notTaskM {x y z : Int} {c : Nat} {o : Obj} (h : (VM x y z).heap c = some o) :
    ∀ size fs, o.2 ≠ .sealed .task size fs := by
  have hm := mem_of_lookup h
  simp only [lM, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact fun _ _ h => nomatch h

/-- **The drop's domain at the call's open release of the root**
(`PhaseCut.release_dropPreGlobal` at the run's opening cut, packability
from the cut at `aarch64_va48`, `PhaseCut.exhausts_packable`): the drop of
the release record's reference to `R`, at `-1`, over the global invariant,
every object allocator-backed. -/
theorem pre₀ {rd : ByteReader} (hV : Va.WF A rd) :
    DropPreGlobal A (m₀ rd).held (single 0x400) (m₀ rd).L (m₀ rd).D 0x400 Va rd :=
  (cut₀ hV).release_dropPreGlobal (fun _ _ _ h => backedM h)
    ⟨(cut₀ hV).exhausts_packable (by decide), fun _ _ _ h => notTaskM h⟩

/-! ## Counterparts -/

/-- **Without the record no drop of a reference to the root is in its
domain**: after the split start, the record consumed, no thread holds
the root. -/
theorem no_pre_m₁ (rd : ByteReader) :
    ¬ DropPreGlobal A (m₁ rd).held (single 0x400) (m₁ rd).L (m₁ rd).D 0x400 (m₁ rd).V (m₁ rd).rd := by
  intro h
  have := h.2.1 0x400
  simp [single, m₁] at this
  exact absurd this (by decide)

/-- The opening state with the root single-threaded at `1`, its record
in flight. -/
def m₀₁ (rd : ByteReader) : GState := { m₀ rd with V := VM 1 SD1 (-2) }

/-- **No opening facts at a single-threaded record target**: the cut
carries the record's target shared, so `PhaseCut.release_dropPreGlobal`
has no case at a root at `1` (the drop's domain there is the call's
whole drop's, `DisciplineP.dropPreGlobal`). -/
theorem no_relOpen_unshared (rd : ByteReader) (W : List Nat) :
    ¬ RelOpen tid 0x400 W (σ (m₀₁ rd)) := by
  intro h
  obtain ⟨o, ho, hu⟩ := h.shared
  cases ho
  exact absurd hu (by decide)

/-- **The opening facts fail with the record consumed**: at the cut
after the drop, the call has no release in flight. -/
theorem no_relOpen_p₅ (rd : ByteReader) (W : List Nat) : ¬ RelOpen tid 0x400 W (σ (p₅ rd)) := by
  intro h
  have := h.recs 0x400
  simp [σ, p₅, m₄] at this

/-- **The opening facts fail at an open window of the call's** (GETWIN-2,
`RelOpen`'s `noWin`): the opening cut with the call's window open, all
else as there. -/
theorem no_relOpen_win (rd : ByteReader) (W : List Nat) :
    ¬ RelOpen tid 0x400 W { σ (m₀ rd) with callWin := some 0x500 } := fun h => by
  have := h.noWin
  cases this

/-- So no cut invariant holds there at the open release's phase. -/
theorem no_cut_rel_p₅ (rd : ByteReader) (E W : List Nat) :
    ¬ PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) E W
      (.base (.rel 0x400 (-1) false)) (σ (p₅ rd)) :=
  fun h => no_relOpen_p₅ rd W h.2.2.2.2

/-- **`RunPublic` rejects a run reaching an unshared object**: the same run,
the child at the active slot single-threaded at `1`. -/
theorem no_pub_unshared (rd : ByteReader) :
    ¬ RunPublic { p₅ rd with V := VM (-1) 1 (-2) } ⟨some (0x400, 2), [], some (tid, 0xC0)⟩ := by
  intro h
  obtain ⟨⟨o, ho, hu⟩, -⟩ := h 0xC0 (.slot (o := R (-1)) (j := 2) rfl rfl (Nat.le_refl _) rfl)
  cases ho
  exact absurd hu (by decide)

/-! ## The window frame of two of #247's statements (GETWIN-2)

`RunState` gained the call's get window token (`RunState.callWin`). Two
of #247's statements conclude `DisciplineS` after a step from hypotheses
that leave the token after it unconstrained, so their old text is false
here: `DisciplineS.callWin` asks an open window's ref to have one get
record. Each now takes the token kept (`hcw`, and for `OtherStepP.cut`
the number of windows on the window's ref kept and no record added on
it, `hrec`). The witnesses run the fixture's real
`finalMT` step from the cut at `σ (m₈ rd)` into its successor with only
the token changed, to `some 0x500`, a ref with no get record. -/

/-- The successor of the fixture's `finalMT` step with the call's window
token set to a ref with no get record. -/
def σwin (rd : ByteReader) : RunState := { σ (m₉ rd) with callWin := some 0x500 }

/-- **#247's `DelStep.disc` needs the token kept**: every hypothesis of
its old text holds at the fixture's `finalMT` step into `σwin`, and its
conclusion fails there. -/
theorem delStep_disc_needs_hcw {rd : ByteReader} (hV : Va.WF A rd) :
    ¬ ∀ {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {c : Nat → Nat} {X : Nat → Prop}
      {s s' : RunState},
      DelStep A c s.g s'.g → DisciplineS Q P hf W s →
      s.g.V.LaidOff A X s.g.rd → s.g.TokensOK →
      (∀ q, c q + s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q +
        s.g.L.count (.incPending q) ≤ s.g.held q) →
      s'.mine = s.mine → s'.mineTok = s.mineTok → s'.hfTok = s.hfTok →
      s'.g.raw = s.g.raw → s'.g.resv = s.g.resv →
      s'.g.marks = s.g.marks.map (Marking.unmark s'.g.D) → s'.g.pend = s.g.pend →
      s.g.PendKept s'.g →
      DisciplineS Q P hf W s' := fun h => by
  obtain ⟨hd, hL, -, ht, -⟩ := cut_m₈ hV
  have hD : DelStep A (fun _ => 0) (σ (m₈ rd)).g (σwin rd).g := (finalL hV).toDelStep
  have h1 := h hD hd hL.1 ht (fun q => by have := hd.committed q; omega)
    rfl rfl rfl rfl rfl rfl rfl (hD.pendKept_disc rfl hd)
  have := (h1.callWin 0x500 rfl).1
  simp [σwin, σ, m₉, GState.winCount] at this

/-- **#247's `OtherStepP.cut` needs the token and the window's records
kept**: every hypothesis of its old text holds at the other-thread image
of the fixture's `finalMT` step into `σwin` (`DelStep.otherStepP_call`,
which reads no window), and its conclusion fails there. -/
theorem otherStepP_cut_needs_win {rd : ByteReader} (hV : Va.WF A rd) :
    ¬ ∀ {Q P : Nat → Prop} {hf : Nat → Nat} {W E : List Nat} {c p : Nat → Nat} {s s' : RunState},
      OtherStepP A [] Q P hf c p s s' → DisciplineS Q P hf W s →
      (∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w)) →
      (∀ d ∈ E, CallExcl s d) → s.LaidE A hf E → s.g.TokensOK →
      DisciplineS Q P hf W s' ∧ (∀ d ∈ E, CallExcl s' d) ∧ s'.LaidE A hf E ∧ s'.g.TokensOK :=
    fun h => by
  obtain ⟨hd, hL, hx, ht, -⟩ := cut_m₈ hV
  have hD : DelStep A (fun _ => 0) (σ (m₈ rd)).g (σwin rd).g := (finalL hV).toDelStep
  have hO := hD.otherStepP_call hd hL.1 ht (fun q => by have := hd.committed q; omega)
    rfl rfl rfl rfl rfl rfl rfl (hD.pendKept_disc rfl hd)
  have := ((h hO hd (fun _ _ => rfl) hx hL ht).1.callWin 0x500 rfl).1
  simp [σwin, σ, m₉, GState.winCount] at this

end LeanObjectModelTests.DelPhase

/-! ## The drop's domain at an open release reached along a run -/

namespace LeanObjectModelTests.DelPhaseEntry

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup globalCount_of_check)
open LeanObjectModelTests.OwnDelSeq

private abbrev A : AddrProfile := .aarch64_va48

/-- The call's one reference at entry, to `Y`, is one of the threads'. -/
theorem mine₀_le (q : Nat) : mine₀ q ≤ held₀ q := by
  by_cases h : q = 0x40
  · subst h; decide
  · have hb : (q == 0x40) = false := beq_false_of_ne h
    simp [mine₀, heldOf, List.lookup, hb]

/-- **The discipline at `OwnDelSeq`'s entry**: no release in flight, the
call holding `Y`, the other thread `X`, `Z` and `W`. -/
theorem discE (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (σ₀ rd) where
  noCallLoan _ h := by simp [σ₀] at h
  inv := ⟨show GlobalCount V₀.heap held₀ [] [] from globalCount_of_check (by decide),
    fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => mine₀_le q
  committed q := by
    rw [GState.markHeld_nil rfl]
    show mine₀ q + 0 + 0 + 0 + 0 ≤ held₀ q
    have := mine₀_le q
    omega
  pendWF := ⟨fun a => by simp [σ₀, GState.pendAcq], fun op h => by simp [σ₀] at h,
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [σ₀] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lS
  threadLocal := (RunState.threadLocal_of_ofList (s := σ₀ fun _ => none) (hf := fun _ => 0) lS).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σ₀])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [σ₀]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The cut invariant at entry** (`PhaseCut.of_idle`), no array exempt. -/
theorem cutE₀ {rd : ByteReader} (hV : V₀.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] [] (.base .idle) (σ₀ rd) :=
  PhaseCut.of_idle ((DisciplineS.iff_nil rfl).mpr (discE rd))
    (RunState.LaidE.nil_iff.mpr (RunState.Laid.of_laid hV.laid)) (fun _ h => nomatch h)
    ⟨List.nodup_nil, by simp [σ₀], by simp [σ₀], by simp [σ₀, V₀]⟩

/-- `seqFull`'s steps to the cut after `X`'s free: the call's test of `Y`,
then the other thread's start and free of `X`. -/
def trE (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₁ rd⟩, ⟨false, single 0x400, fun _ => 0, σ₂ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, σ₃ rd⟩]

/-- **The run from entry to the open release** (`SeqRD`): the call's test
of `Y` at `-1` (`OwnE_R`'s check), then the other thread's start and free
of `X` at the release phase (`EnvE_R`). -/
theorem seqE {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base .idle) (σ₀ rd) (trE rd)
      (.base (.rel 0x40 (-1) false)) :=
  .own (.inl ⟨.idle, .rel 0x40 (-1) false, rfl, rfl, .inr (.inl ⟨0x40, -1, false, rfl, rfl, checkY rd hV⟩)⟩)
    (fun _ h => by simp [σ₀] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₀] at hw) <|
  .env (envStartX rd hV) (.inl ⟨_, _, rfl, rfl, rfl,
      relFrameK rfl rfl rfl (by simp [σ₁, σ₀]) (by simp [σ₂])⟩) <|
  .env (envFreeX rd hV) (.inl ⟨_, _, rfl, rfl, rfl,
      relFrameK rfl rfl rfl (by simp [σ₂]) (by simp [σ₃, e])⟩) <|
  .done _ _ _

/-- **The layout obligation at the run's one own edge** (`OwnLayOb`, no
array exempt): the test changes no view and no writer is in flight. -/
theorem obE (rd : ByteReader) :
    ∀ (pre post : List RunStep) (c p : Nat → Nat) (s₁ : RunState),
      trE rd = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ₀ rd) pre) s₁ := by
  intro pre post c p s₁ e
  rcases pre with _ | ⟨st₁, _ | ⟨st₂, _ | ⟨st₃, pre⟩⟩⟩
  · simp only [trE, List.nil_append, List.cons.injEq, RunStep.mk.injEq] at e
    obtain ⟨⟨-, -, -, rfl⟩, -⟩ := e
    refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w h => by simp [RunStep.last, σ₀] at h,
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    change V₀.heap b = none at h
    change V₀.heap b = some o at h₁
    rw [h] at h₁; cases h₁
  · simp [trE] at e
  · simp [trE] at e
  · simp [trE] at e

/-- Every object at entry is allocator-backed: four boxes, each in its
block. -/
theorem backed₀ {c : Nat} {o : Obj} (h : V₀.heap c = some o) : AllocBacked V₀ c o := by
  have hm := mem_of_lookup h
  simp only [lS, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨16, by decide⟩

/-- After `X`'s free the heap is the entry's without `X`. -/
theorem heap₁_back {c : Nat} {o : Obj} (h : V₁.heap c = some o) : V₀.heap c = some o ∧ c ≠ 0x400 := by
  simp only [V₁, AllocView.freeObj, LeanHeap.erase] at h
  split at h
  · cases h
  · exact ⟨h, by assumption⟩

/-- And its objects are still each in its block. -/
theorem backed₁ {c : Nat} {o : Obj} (h : V₁.heap c = some o) : AllocBacked V₁ c o := by
  obtain ⟨h₀, hc⟩ := heap₁_back h
  have hm := mem_of_lookup h₀
  simp only [lS, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hc
  all_goals exact ⟨16, by decide⟩

/-- **The other thread's edges keep allocator backing**: every state of
the run has its objects in their blocks. -/
theorem keptE (rd : ByteReader) :
    ∀ (pre post : List RunStep) (c p : Nat → Nat) (u₁ : RunState),
      trE rd = pre ++ ⟨false, c, p, u₁⟩ :: post →
      (RunStep.last (σ₀ rd) pre).g.BackingKept u₁.g := by
  intro pre post c p u₁ e x o o' _ h' _
  have hu : u₁ ∈ (trE rd).map RunStep.post :=
    List.mem_map.mpr ⟨⟨false, c, p, u₁⟩, by rw [e]; simp, rfl⟩
  simp only [trE, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact backed₀ h'
  · exact backed₀ h'
  · exact backed₁ h'

/-- No object after `X`'s free is a task. -/
theorem notTask₁ {c : Nat} {o : Obj} (h : V₁.heap c = some o) : ∀ size fs, o.2 ≠ .sealed .task size fs := by
  have hm := mem_of_lookup (heap₁_back h).1
  simp only [lS, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun _ _ h => nomatch h

/-- **The cut invariant at the open release, from entry** (`SeqRD.phase`):
through the call's test of `Y` (the opening facts from `OwnRel.check`)
and the other thread's start and free of `X` (`EnvE_R`). -/
theorem cutE₃ {rd : ByteReader} (hV : V₀.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (GRunS.endW [] (σ₀ rd) (trE rd)) (.base (.rel 0x40 (-1) false)) (σ₃ rd) :=
  SeqRD.phase (Ψ := []) (Q₀ := fun _ => False) (seqE rd hV) (fun _ h => h) (fun _ h => h.elim)
    (fun _ => []) (fun pre post c p s₁ _ _ e _ => obE rd pre post c p s₁ e)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutE₀ hV)

/-- **The drop's domain at the open release reached from entry**
(`SeqRD.release_dropPreGlobal` on a run with an own check edge and two
other threads' edges, one a free, allocator backing kept along them):
the drop of the release record's reference to `Y`, at `-1`, over the
global invariant, at the cut after `X`'s free. Packability is the cut's
(`PhaseCut.exhausts_packable`, `cutE₃`). -/
theorem preE {rd : ByteReader} (hV : V₀.WF A rd) :
    DropPreGlobal A held₂ (single 0x40) [] [] 0x40 V₁ rd :=
  SeqRD.release_dropPreGlobal (Ψ := []) (Q₀ := fun _ => False) (seqE rd hV) (fun _ h => h)
    (fun _ h => h.elim) (fun _ => []) (fun pre post c p s₁ _ _ e _ => obE rd pre post c p s₁ e)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutE₀ hV) (fun _ _ h _ => backed₀ h)
    (keptE rd) ⟨(cutE₃ hV).exhausts_packable (by decide), fun _ _ _ h => notTask₁ h⟩

/-- The run's witness exists. -/
example : ∃ rd, V₀.WF A rd := wf₀

end LeanObjectModelTests.DelPhaseEntry

/-! ## The drop's domain at an exhausted child: packability used -/

namespace LeanObjectModelTests.DelPhaseExhaust

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup globalCount_of_check)
open LeanObjectModelTests.RelySteps (box)

private abbrev A : AddrProfile := .aarch64_va48

/-- The call's thread. -/
abbrev tid : Nat := 7

/-- The root, multi-threaded at `-1`, its one field the child; the child,
multi-threaded at `-1`, its one reference the root's field. -/
def root : Obj := (⟨-1, 16, 1, 0⟩, .ctor [0x80] [])
def lK : List (Nat × Obj) := [(0x40, root), (0x80, box (-1))]
def VK : AllocView := ⟨.ofList lK, [], [(0x40, 16), (0x80, 16)]⟩

theorem wfK : ∃ rd, VK.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lK) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VK], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ VK.blocks, ((LeanHeap.ofList lK b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lK, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList lK b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VK] at hq

/-- The call's open release of the root: its one reference, the threads'
only one, parked in the record. -/
def sK (rd : ByteReader) : RunState :=
  ⟨⟨VK, rd, heldOf [(0x40, 1)], [], [], [], [], [], [], [.release tid 0x40]⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

theorem committedK (rd : ByteReader) (q : Nat) :
    (sK rd).mine q + (fun _ => 0) q + (sK rd).g.markHeld q + (sK rd).g.pendHeld q +
      (sK rd).g.L.count (.incPending q) ≤ (sK rd).g.held q := by
  rw [GState.markHeld_nil rfl]
  show 0 + 0 + 0 + (single 0x40 q + 0) + 0 ≤ heldOf [(0x40, 1)] q
  by_cases h : q = 0x40
  · subst h; decide
  · simp [single, h]

/-- **The discipline at the open release.** -/
theorem discK (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sK rd) where
  noCallLoan _ h := by simp only [sK, List.mem_singleton] at h; subst h; rfl
  inv := ⟨show GlobalCount VK.heap (heldOf [(0x40, 1)]) [] [] from globalCount_of_check (by decide),
    fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := committedK rd
  pendWF := ⟨fun a => by simp [sK, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [sK, List.mem_singleton] at h; subst h; show tid < threadBound; decide,
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [sK] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lK
  threadLocal := (RunState.threadLocal_of_ofList (s := sK fun _ => none) (hf := fun _ => 0) lK).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sK])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [sK]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The opening facts** at the call's open release of the root. -/
theorem relOpenK (rd : ByteReader) : RelOpen tid 0x40 [] (sK rd) where
  recs b := by
    by_cases h : b = 0x40
    · subst h; simp [sK]
    · simp [sK, h, Ne.symm h]
  noDel _ := rfl
  noMark _ := rfl
  noCheck _ := by simp [sK]
  idle := GState.callIdle_nil rfl
  idx := rfl
  bound := by decide
  shared := ⟨root, rfl, by decide⟩
  noWin := rfl

/-- **The cut invariant at the open release**, no array exempt. -/
theorem cutK {rd : ByteReader} (hV : VK.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] []
      (.base (.rel 0x40 (-1) false)) (sK rd) :=
  ⟨(DisciplineS.iff_nil rfl).mpr (discK rd), RunState.LaidE.nil_iff.mpr (RunState.Laid.of_laid hV.laid),
    (fun _ h => nomatch h), ⟨List.nodup_nil, by simp [sK], by simp [sK], by simp [sK, VK]⟩,
    relOpenK rd⟩

/-- Both objects are allocator-backed and neither is a task. -/
theorem objK {c : Nat} {o : Obj} (h : VK.heap c = some o) :
    AllocBacked VK c o ∧ ∀ size fs, o.2 ≠ .sealed .task size fs := by
  have hm := mem_of_lookup h
  simp only [lK, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨⟨16, by decide⟩, fun _ _ h => nomatch h⟩

/-- **The drop's domain at the call's open release of the root**
(`PhaseCut.release_dropPreGlobal_top`, packability from the cut). -/
theorem preK {rd : ByteReader} (hV : VK.WF A rd) :
    DropPreGlobal A (heldOf [(0x40, 1)]) (single 0x40) [] [] 0x40 VK rd :=
  (cutK hV).release_dropPreGlobal_top (by decide) (fun _ _ _ h => (objK h).1)
    (fun _ _ _ h => (objK h).2)

/-- The root's count the drop exhausts. -/
theorem exhRoot : DropExhausts VK.heap 0x40 0x40 :=
  .mk (o := root) (n := 1) [] rfl (by decide) List.nodup_nil (fun _ h => nomatch h) (by decide)

/-- **The child's count the drop exhausts**: its one reference is the
root's field. -/
theorem exhChild : DropExhausts VK.heap 0x40 0x80 :=
  .mk (o := box (-1)) (n := 1) [0x40] rfl (by decide) (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact exhRoot) (by decide)

/-- **The exhausted child is packable**, from the drop's domain
(`DropFrees`), packability derived from the cut
(`PhaseCut.exhausts_packable`). -/
theorem packChild {rd : ByteReader} (hV : VK.WF A rd) : Packable 0x80 :=
  ((preK hV).2.2.2.2.2 0x80 exhChild (box (-1)) rfl).2.2.1 (by decide)

end LeanObjectModelTests.DelPhaseExhaust

/-! ## A queued object with a field: public reach through it -/

namespace LeanObjectModelTests.DelPhaseQueue

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup globalCount_of_check)
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun (tid σ wr wr_at wr_writes wr_rc rcUpd loopM)

private abbrev A : AddrProfile := .aarch64_va48

/-- The root, multi-threaded, its one field `B`; `B`, multi-threaded at
`-1`, its one reference the root's field, its one field the child `C`;
`C`, multi-threaded at `-2`, referenced by `B`'s field and by one other
thread. -/
def RQ (rc : Int) : Obj := (⟨rc, 16, 1, 0⟩, .ctor [0x40] [])
def BQ : Obj := (⟨-1, 16, 1, 0⟩, .ctor [0x80] [])
def lQ (rR : Int) : List (Nat × Obj) := [(0x400, RQ rR), (0x40, BQ), (0x80, box (-2))]
def HQ (rR : Int) : LeanHeap := .ofList (lQ rR)
def blocksQ : List (Nat × Nat) := [(0x400, 16), (0x40, 16), (0x80, 16)]
def VQ (rR : Int) : AllocView := ⟨HQ rR, [], blocksQ⟩

theorem wfQ : ∃ rd, (VQ (-1)).WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lQ (-1)) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VQ], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ (VQ (-1)).blocks, ((LeanHeap.ofList (lQ (-1)) b.1).any
      fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lQ (-1), p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (lQ (-1)) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VQ] at hq

theorem setRc_RQ (rR x : Int) : (HQ rR).setRc 0x400 x = HQ x := by
  funext a
  by_cases h : a = 0x400
  · subst h; simp [LeanHeap.setRc, HQ, lQ, LeanHeap.ofList, RQ]
  · have hb : (a == 0x400) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, HQ, lQ, LeanHeap.ofList, h, List.lookup, hb]

theorem HQ_ne_R {x y : Int} {c : Nat} (hc : c ≠ 0x400) : HQ x c = HQ y c := by
  rw [← setRc_RQ y x]; simp [LeanHeap.setRc, hc]

theorem VQ_R (x y : Int) : VQ x = { VQ y with heap := (VQ y).heap.setRc 0x400 x } := by
  show VQ x = (⟨(HQ y).setRc 0x400 x, [], blocksQ⟩ : AllocView); rw [setRc_RQ]; rfl

/-- The shadow view, the root's count at `0` as the start's write leaves
its bytes, gives the other objects' count words. -/
theorem cwQ {rd : ByteReader} {c : Nat} (h : CountWordAt A (VQ 0) rd c) (hc : c ≠ 0x400) :
    CountWordAt A (VQ (-1)) rd c := by
  obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := h
  refine ⟨o, ?_, h1, h2, h3, h4, fun hd => ?_⟩
  · show HQ (-1) c = some o; rw [HQ_ne_R hc (y := 0)]; exact ho
  · rw [VQ_R (-1) 0]; exact (h5 hd).setRc

theorem scanRQ {rd : ByteReader} {k : Nat} (hwf : (RQ (-1)).WF) (h : DelScanRead rd 0x400 (RQ 0) k) :
    DelScanRead rd 0x400 (RQ (-1)) k := by
  unfold DelScanRead at h ⊢; exact ⟨hwf, h.2.1, h.2.2⟩

/-- The start's write of the root's count, then the push's link at `B`. -/
def rd₁ (rd : ByteReader) : ByteReader := wr rd 0x400 (rcBytes 0)
def rd₂ (rd : ByteReader) : ByteReader := wr (rd₁ rd) 0x40 (leBytes 6 0)

/-- The open release of the root; the start; the test at `B`, at `-1`,
the record opened; the exhausting add, `B` queued with its field still to
visit. -/
def n₀ (rd : ByteReader) : GState :=
  ⟨VQ (-1), rd, heldOf [(0x400, 1), (0x80, 1)], [], [], [], [], [], [], [.release tid 0x400]⟩
def n₁ (rd : ByteReader) : GState :=
  ⟨VQ (-1), rd₁ rd, heldOf [(0x80, 1)], [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], []⟩
def n₂ (rd : ByteReader) : GState :=
  ⟨VQ (-1), rd₁ rd, heldOf [(0x80, 1)], [], [0x400], [⟨some (0x400, 0), [], some (tid, 0x40)⟩],
    [], [], [], []⟩
def n₃ (rd : ByteReader) : GState :=
  ⟨VQ (-1), rd₂ rd, heldOf [(0x80, 1)], [.stale 0x400 0x40], [0x40, 0x400],
    [⟨some (0x400, 1), [0x40], none⟩], [], [], [], []⟩

/-- `decide` on a goal about these states, their fields unfolded. -/
syntax "qdec" : tactic
macro_rules
  | `(tactic| qdec) => `(tactic| first
    | (dsimp only [n₀, n₁, n₂, n₃, σ]; decide)
    | decide)

theorem heldStartQ :
    heldOf [(0x80, 1)] = fun q => heldOf [(0x400, 1), (0x80, 1)] q - single 0x400 q := by
  funext q
  by_cases h : q = 0x400
  · subst h; decide
  · have hb : (q == 0x400) = false := beq_false_of_ne h
    simp [heldOf, List.lookup, single, h, hb]

section Steps
variable {rd : ByteReader} (hV : (VQ (-1)).WF A rd)
include hV

theorem wfRQ : (RQ (-1)).WF := (hV.1.objAt (show (VQ (-1)).heap 0x400 = some (RQ (-1)) from rfl)).2.1

theorem hW₁ : (VQ 0).WF A (rd₁ rd) :=
  hV.rcUpdate (f := fun _ => 0) (rcUpd (o := RQ (-1)) rfl rfl
    (by show VQ 0 = (⟨(HQ (-1)).setRc 0x400 0, [], blocksQ⟩ : AllocView); rw [setRc_RQ]; rfl))
    fun _ _ => by decide

theorem startQ : DelStepAt A (.start tid 0x400) (single 0x400) (n₀ rd) (n₁ rd) :=
  .start (a := 0x400) (o := RQ (-1)) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by qdec) (by qdec) (fun _ h => by cases h) (fun _ => rfl) (hV.countWordAt rfl)
    ⟨16, List.mem_cons_self⟩ rfl (wr_rc _ _ _) (fun _ => wr_at _ _ _) (fun h => absurd h (by qdec))
    heldStartQ rfl rfl rfl rfl

theorem ownStartQ : OwnDelStart A tid 0x400 (single 0x400) (fun _ => 0) (σ (n₀ rd)) (σ (n₁ rd)) :=
  .start (o := RQ (-1)) List.mem_cons_self rfl rfl (fun _ h => by cases h) (startQ hV) rfl rfl rfl
    (by qdec) rfl rfl rfl rfl rfl

/-- **The test at `B`, at `-1`**: the record opened. -/
theorem checkQ : DelStepAt A (.check 0 tid 0x400 0 0x40 (-1)) (fun _ => 0) (n₁ rd) (n₂ rd) :=
  .check (r := ⟨some (0x400, 0), [], none⟩) (o := RQ (-1)) (ow := BQ) rfl rfl rfl rfl
    (by qdec) (scanRQ (wfRQ hV) (((hW₁ hV).1.objAt rfl).delScanRead 0)) rfl
    (cwQ ((hW₁ hV).countWordAt rfl) (by qdec)) (by qdec) ⟨BQ, rfl, rfl⟩ (by qdec)
    (by qdec) (by qdec) (by simp [n₁, GState.releasers, DelRun.releaser?]) rfl rfl rfl rfl rfl rfl rfl

theorem highQ : ∀ j < 2, ((rd₁ rd) (0x40 + Layout.offOther + j)).isSome := fun j hj => by
  have := ((hW₁ hV).1.objAt (show (VQ 0).heap 0x40 = some BQ from rfl)).topBytes j
    (by simpa using hj)
  rw [this]; rfl

/-- **The exhausting add at `-1`, the record open** (`finalMT`): `B`
queued, its field to `C` still to visit. -/
theorem finalQ : DelStepAt A (.finalMT 0 tid 0x400 0 0x40) (fun _ => 0) (n₂ rd) (n₃ rd) :=
  .finalMT (r := ⟨some (0x400, 0), [], some (tid, 0x40)⟩) (o := RQ (-1)) (ow := BQ) rfl rfl
    rfl rfl (by qdec) (scanRQ (wfRQ hV) (((hW₁ hV).1.objAt rfl).delScanRead 0)) rfl
    (cwQ ((hW₁ hV).countWordAt rfl) (by qdec)) rfl (by qdec) (by qdec)
    (fun x => List.count_eq_zero.2 (by simp [n₂])) (fun _ _ => ⟨nofun, nofun⟩)
    ⟨16, by qdec⟩ (by unfold Packable; decide) rfl (wr_writes _ _ _) (wr_at _ _ _) rfl rfl rfl
    rfl (highQ hV) rfl

end Steps

/-! ### The opening cut -/

theorem committedQ (rd : ByteReader) (q : Nat) :
    (σ (n₀ rd)).mine q + (fun _ => 0) q + (σ (n₀ rd)).g.markHeld q + (σ (n₀ rd)).g.pendHeld q +
      (σ (n₀ rd)).g.L.count (.incPending q) ≤ (σ (n₀ rd)).g.held q := by
  rw [GState.markHeld_nil rfl]
  show 0 + 0 + 0 + (single 0x400 q + 0) + 0 ≤ heldOf [(0x400, 1), (0x80, 1)] q
  by_cases h : q = 0x400
  · subst h; decide
  · simp [single, h]

/-- **The discipline at the open release**: the root's one reference
parked in the record, `C`'s other one the other thread's. -/
theorem discQ (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (σ (n₀ rd)) where
  noCallLoan _ h := by simp only [σ, n₀, List.mem_singleton] at h; subst h; rfl
  inv := ⟨show GlobalCount (HQ (-1)) (heldOf [(0x400, 1), (0x80, 1)]) [] [] from
      globalCount_of_check (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := committedQ rd
  pendWF := ⟨fun a => by simp [σ, n₀, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [σ, n₀, List.mem_singleton] at h; subst h; show tid < threadBound; decide,
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [σ, n₀] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lQ (-1))
  threadLocal := (RunState.threadLocal_of_ofList (s := σ (n₀ fun _ => none)) (hf := fun _ => 0)
    (lQ (-1))).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σ, n₀])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [σ, n₀]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem relOpenQ (rd : ByteReader) : RelOpen tid 0x400 [] (σ (n₀ rd)) where
  recs b := by
    by_cases h : b = 0x400
    · subst h; simp [σ, n₀]
    · simp [σ, n₀, h, Ne.symm h]
  noDel _ := rfl
  noMark _ := rfl
  noCheck _ := by simp [σ, n₀]
  idle := GState.callIdle_nil rfl
  idx := rfl
  bound := by decide
  shared := ⟨RQ (-1), rfl, by decide⟩
  noWin := rfl

theorem cutQ₀ {rd : ByteReader} (hV : (VQ (-1)).WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] []
      (.base (.rel 0x400 (-1) false)) (σ (n₀ rd)) :=
  ⟨(DisciplineS.iff_nil rfl).mpr (discQ rd), RunState.LaidE.nil_iff.mpr (RunState.Laid.of_laid hV.laid),
    (fun _ h => nomatch h), ⟨List.nodup_nil, by simp [σ, n₀], by simp [σ, n₀], by simp [σ, n₀, VQ]⟩,
    relOpenQ rd⟩

/-! ### The run and its cut -/

def trQ (rd : ByteReader) : List RunStep :=
  [⟨true, single 0x400, fun _ => 0, σ (n₁ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (n₂ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (n₃ rd)⟩]

/-- **The run to the queued `B`** (`SeqRD`): the call's start at the root
(`OwnDelStart`), its test at `B` and the exhausting add (`OwnDelLoop`). -/
theorem runQ {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} (rd : ByteReader) (hV : (VQ (-1)).WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (n₀ rd)) (trQ rd)
      (.del 0x400 0) :=
  .own (.inr (.inl ⟨0x400, -1, false, rfl, rfl, ownStartQ hV⟩)) (fun _ h => by simp [σ, n₀] at h)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₀, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₀, PendingOp.writer?] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkQ hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, n₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₁] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (finalQ hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, n₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₂] at hw) (.done _ _ _)

/-- Every state of the run has the same view and no writer in flight. -/
theorem cuts_trQ (rd : ByteReader) :
    ∀ u ∈ σ (n₀ rd) :: (trQ rd).map RunStep.post,
      u.g.V = VQ (-1) ∧ ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu
  simp only [trQ, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> exact ⟨rfl, fun w => by simp [σ, n₀, n₁, n₂, n₃]⟩

/-- **The cut invariant with `B` queued** (`SeqRD.phase`). -/
theorem cutQ₃ {rd : ByteReader} (hV : (VQ (-1)).WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (GRunS.endW [] (σ (n₀ rd)) (trQ rd)) (.del 0x400 0) (σ (n₃ rd)) :=
  SeqRD.phase (Ψ := []) (Q₀ := fun _ => False) (runQ rd hV) (fun _ h => h) (fun _ h => h.elim)
    (fun _ => [])
    (fun pre post c p s₁ _ _ e _ => by
      have h₁ := RunStep.last_mem_cuts (σ (n₀ rd)) pre (⟨true, c, p, s₁⟩ :: post)
      rw [← e] at h₁
      have h₂ : s₁ ∈ σ (n₀ rd) :: (trQ rd).map RunStep.post :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨true, c, p, s₁⟩, by rw [e]; simp, rfl⟩)
      obtain ⟨hV₁, hw⟩ := cuts_trQ rd _ h₁
      obtain ⟨hV₂, -⟩ := cuts_trQ rd _ h₂
      refine ⟨(fun _ h => nomatch h), fun b o h h' => ?_, fun w h => absurd h (hw w),
        (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      rw [hV₁] at h; rw [hV₂, h] at h'; cases h')
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutQ₀ hV)

/-- The run at that cut: the root's slot done, `B` queued. -/
def rQ : DelRun := ⟨some (0x400, 1), [0x40], none⟩

/-- **The run's reach is public through the queued object's field**
(`RunPublic`, from the cut invariant). -/
theorem pubQ {rd : ByteReader} (hV : (VQ (-1)).WF A rd) : RunPublic (n₃ rd) rQ := by
  obtain ⟨-, -, -, -, -, -, r, hr, hpub, -⟩ := cutQ₃ hV
  cases hr
  exact hpub

/-- The run reaches `C` through `B`'s field (`RunReach.queued`), and only
so: the root's slots are done. -/
theorem reachC (rd : ByteReader) : RunReach (n₃ rd) rQ 0x80 :=
  .queued (o := BQ) (j := 0) List.mem_cons_self rfl rfl

/-- **So `C`, reached through `B`'s field, is public**: allocated and
shared, unmarked and unreserved. -/
theorem pubC {rd : ByteReader} (hV : (VQ (-1)).WF A rd) :
    (∃ o, (n₃ rd).V.heap 0x80 = some o ∧ isUnshared o.1.rc = false) ∧
      ¬ (n₃ rd).Marked 0x80 ∧ ¬ (n₃ rd).Reserved 0x80 :=
  pubQ hV 0x80 (reachC rd)

/-- **The fact does work**: with `C` single-threaded (count `1`) the same
run, `B` queued, has no public reach, the queued field reaching `C`. -/
theorem no_pub_unsharedQ (rd : ByteReader) :
    ¬ RunPublic { n₃ rd with V := { VQ (-1) with heap := (HQ (-1)).setRc 0x80 1 } } rQ := by
  intro h
  obtain ⟨⟨o, ho, hu⟩, -⟩ := h 0x80 (.queued (o := BQ) (j := 0) List.mem_cons_self rfl rfl)
  simp [LeanHeap.setRc, HQ, lQ, LeanHeap.ofList] at ho
  obtain ⟨_, _, -, rfl⟩ := ho
  exact absurd hu (by simp [isUnshared])

/-- The run's witness exists. -/
example : ∃ rd, (VQ (-1)).WF A rd := wfQ

end LeanObjectModelTests.DelPhaseQueue
