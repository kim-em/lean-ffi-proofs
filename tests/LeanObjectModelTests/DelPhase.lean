/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.DelRecord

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
- **The drop's domain at the open release** (`pre₀`): at the run's
  opening cut, `SeqRD.release_dropPreGlobal` gives the drop of the
  record's reference to the root in its domain (`DropPreGlobal`), the
  allocator backing the run's (`kept_trP`), packability from the cut
  (`PhaseCut.exhausts_packable`), no object a task (`notTaskM`).
- **Counterparts, where the facts do work**: the opening facts fail at
  the same cut (`no_relOpen_p₅`: the record is consumed), so no cut
  invariant holds there at the open release's phase (`no_cut_rel_p₅`);
  and `RunPublic` fails on the same run with the child single-threaded
  (`no_pub_unshared`); with the record consumed no drop of a reference
  to the root is in its domain (`no_pre_m₁`); and no cut at the open
  release has a single-threaded record target (`no_relOpen_unshared`).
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

theorem tokens₀ (rd : ByteReader) : (σ (m₀ rd)).g.TokensOK :=
  ⟨List.nodup_nil, by simp [σ, m₀], by simp [σ, m₀], by simp [σ, m₀, Va, VM]⟩

/-- **The cut invariant at the opening cut**, no array exempt. -/
theorem cut₀ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] []
      (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) :=
  ⟨DisciplineS.iff_nil.mpr (disc₀ rd), RunState.LaidE.nil_iff.mpr (RunState.Laid.of_laid hV.laid),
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

/-- **The layout obligations at every cut of the run** (`OwnLayOb`, no
array exempt): no state allocates, and no writer is in flight. -/
theorem ob_trP (rd : ByteReader) {u u₁ : RunState}
    (hu : u ∈ σ (m₀ rd) :: (trP rd).map RunStep.post)
    (hu₁ : u₁ ∈ σ (m₀ rd) :: (trP rd).map RunStep.post) : OwnLayOb A (fun _ => 0) [] [] u u₁ := by
  obtain ⟨⟨x, y, z, hH⟩, hw⟩ := cuts_trP rd u hu
  obtain ⟨⟨x', y', z', hH₁⟩, -⟩ := cuts_trP rd u₁ hu₁
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w h => absurd h (hw w),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [hH] at h; rw [hH₁] at h₁
  rw [show (VM x' y' z').heap b = HM x' y' z' b from rfl,
    HM_none (show HM x y z b = none from h)] at h₁
  cases h₁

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

/-- The run's other threads' edge keeps allocator backing. -/
theorem kept_trP (rd : ByteReader) :
    ∀ (pre post : List RunStep) (c p : Nat → Nat) (u₁ : RunState),
      [] ++ trP rd = pre ++ ⟨false, c, p, u₁⟩ :: post →
      (RunStep.last (σ (m₀ rd)) pre).g.BackingKept u₁.g := by
  intro pre post c p u₁ e x o o' _ h' _
  have h₂ : u₁ ∈ σ (m₀ rd) :: (trP rd).map RunStep.post :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨false, c, p, u₁⟩, by
      rw [show trP rd = [] ++ trP rd from rfl, e]; simp, rfl⟩)
  obtain ⟨⟨x', y', z', hH⟩, -⟩ := cuts_trP rd u₁ h₂
  rw [hH] at h' ⊢
  exact backedM h'

/-- **The drop's domain at the call's open release of the root**
(`SeqRD.release_dropPreGlobal` at the run's opening cut, packability from
the cut at `aarch64_va48`, `PhaseCut.exhausts_packable`): the drop of the
release record's reference to `R`, at `-1`, over the global invariant.
Allocator backing at the cut is the run's (`SeqRD.heapBacked_cut`), the
other thread's drop keeping it. -/
theorem pre₀ {rd : ByteReader} (hV : Va.WF A rd) :
    DropPreGlobal A (m₀ rd).held (single 0x400) (m₀ rd).L (m₀ rd).D 0x400 Va rd :=
  SeqRD.release_dropPreGlobal (tr₁ := []) (prefixP (Ψ := []) (Q₀ := fun _ => False)
    (Q := fun _ => False) (P := fun _ => False) rd hV)
    (fun c o h _ => backedM h) (kept_trP rd) (cut₀ hV)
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

end LeanObjectModelTests.DelPhase
