/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.TempRunS

/-!
# Tests: a run's counts replayed, and the episode budget (OP3-6a)

- **The race replayed** (`race_replay`): `TempRunS`'s race, thread 1's
  test and the call's at `LEAN_RC_STICKY + 1`, thread 1's landing crossing
  into the frozen band, the call's landing at the frozen count. Two real
  landings (`race_lands`), the call's through `RawLand`; the budget at
  every cut (`race_budget`), `Headroom` at every cut both directly
  (`race_headroom`) and through `headroomAt` (`race_headroomAt`, from the
  discipline at entry, `race_disc`), and the sequencing witness
  recovered (`race_seq`). The crossing leaves the spend above the deficit
  (`race_crossing`), the call's landing keeps it so (`race_after`).
- **Over budget** (`over_not_budget`, `over_not_headroom`): a replayed
  cut (`over_replay`), its box low in the frozen band with a stale check in flight: the
  budget fails, and so does `Headroom`.
- **The entry spend**: (i) a crossing's real spend above the deficit
  (`cross_real_spend`): the budget fails at the real spend
  (`cross_not_budget`) and passes at the deficit (`cross_budget_deficit`);
  (ii) a spend below the deficit rejected (`below_rejected`); (iii) an
  episode begun at `LEAN_RC_STICKY` with no spend, only landings since,
  charged exactly its deficits (`exact_replay`, `exact_spend`).
-/

namespace LeanObjectModelTests.EpisodeReplay

open LeanObjectModel LeanObjectModel.EpisodeReplay LeanObjectModelTests
open LeanObjectModel.ActorWitness (Shared Frozen)
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw apart_Vw lw)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.StaleInc (S pInc LS ledgerWF_LS)
open LeanObjectModelTests.TempRunS (r m₀ m₁ Q hf gc gc_extent Vw_eq heap_none access Rm R0 R1 R2 R2a R3
  checkT1 checkR landT1 landR primR2 envC1 envT1 own_checkR own_landR)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Numbers -/

theorem frozen_S : Frozen S := ⟨by decide, by decide⟩
theorem frozen_S1 : Frozen (S - 1) := ⟨by decide, by decide⟩
theorem not_frozen_S1 : ¬ Frozen (S + 1) := fun h => absurd h.2 (by decide)
theorem shared_S1 : Shared (S + 1) := ⟨by decide, by decide⟩
theorem not_shared_0 : ¬ Shared 0 := fun h => absurd h.2 (by decide)
theorem not_frozen_0 : ¬ Frozen 0 := fun h => absurd h.2 (by decide)

theorem deficit_S : deficit S = 0 := by
  unfold deficit; rw [ite_eq_left frozen_S]; decide
theorem deficit_S1 : deficit (S - 1) = 1 := by
  unfold deficit; rw [ite_eq_left frozen_S1]; decide

/-! ## The race's history -/

/-- The call (thread 0) of `TempRunS`'s race. -/
def C : Context := ⟨A, [], Q, Q, Q, hf, 0⟩

/-- Thread 1's stale check and the call's. -/
def t1 : Ticket := ⟨1, 0x40, 1, .staleCheck 1 0x40, none⟩
def t0 : Ticket := ⟨0, 0x40, 1, .staleCheck 0 0x40, none⟩

/-- The race's live counts: the box at `rc` with spend `sp`, the
constructor at `0x100` persistent. -/
def cells (rc : Int) (sp : Nat) : Nat → Option Cell := fun a =>
  if a = 0x40 then some ⟨rc, sp⟩ else if a = 0x100 then some ⟨0, 0⟩ else none

def x0 : Snapshot := ⟨cells (S + 1) 0, []⟩
def x1 : Snapshot := ⟨cells (S + 1) 0, [t1]⟩
def x2 : Snapshot := ⟨cells (S + 1) 0, [t0, t1]⟩
/-- After thread 1's crossing landing: frozen at `LEAN_RC_STICKY`, spend 1,
deficit 0. -/
def x3 : Snapshot := ⟨cells S 1, [t0]⟩
/-- After the call's landing: `LEAN_RC_STICKY - 1`, spend 2, deficit 1. -/
def x4 : Snapshot := ⟨cells (S - 1) 2, []⟩

def hist : History :=
  ⟨x0, [⟨.opens t1, none, x1⟩, ⟨.opens t0, some (.check (S + 1)), x2⟩,
    ⟨.lands t1, none, x3⟩, ⟨.lands t0, some .land, x4⟩]⟩

def tr : List RunStep :=
  [⟨false, fun _ => 0, fun _ => 0, r R0 m₀⟩, ⟨true, fun _ => 0, fun _ => 0, r R1 m₀⟩,
    ⟨false, fun _ => 0, pInc, r R2 m₀⟩, ⟨true, fun _ => 0, pInc, r R3 m₁⟩]

theorem cells_some {rc : Int} {sp : Nat} {a : Nat} {v : Cell} (h : cells rc sp a = some v) :
    (a = 0x40 ∧ v = ⟨rc, sp⟩) ∨ (a = 0x100 ∧ v = ⟨0, 0⟩) := by
  unfold cells at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr ⟨by assumption, rfl⟩
    · cases h

theorem cells_40 (rc : Int) (sp : Nat) : cells rc sp 0x40 = some ⟨rc, sp⟩ := rfl
theorem cells_100 (rc : Int) (sp : Nat) : cells rc sp 0x100 = some ⟨0, 0⟩ := rfl

theorem cells_wf {rc : Int} (hr : RcRange rc) (sp : Nat) :
    ∀ a v, cells rc sp a = some v → RcRange v.rc := by
  intro a v h
  rcases cells_some h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hr
  · unfold RcRange; decide

theorem t1_wf : t1.WF := ⟨by decide, by decide, rfl⟩
theorem t0_wf : t0.WF := ⟨by decide, by decide, rfl⟩

theorem snap_wf {rc : Int} {sp : Nat} {l : List Ticket} (hr : RcRange rc) (hs : Shared rc)
    (hn : (l.map Ticket.id).Nodup) (hl : ∀ t ∈ l, t.WF ∧ t.target = 0x40) :
    Snapshot.WF ⟨cells rc sp, l⟩ :=
  ⟨cells_wf hr sp, hn, fun t ht => ⟨(hl t ht).1, ⟨rc, sp⟩, by rw [(hl t ht).2]; rfl, hs⟩⟩

theorem all_40 {t : Ticket} (ht : t ∈ [t0, t1]) : t.WF ∧ t.target = 0x40 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨t0_wf, rfl⟩
  · exact ⟨t1_wf, rfl⟩

theorem rr_S1 : RcRange (S + 1) := by unfold RcRange; decide
theorem rr_S : RcRange S := by unfold RcRange; decide
theorem rr_S1' : RcRange (S - 1) := by unfold RcRange; decide

theorem hist_wf : ∀ x ∈ hist.cuts, x.WF := by
  intro x hx
  simp only [hist, History.cuts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact snap_wf rr_S1 shared_S1 List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
  · exact snap_wf rr_S1 shared_S1 (by decide) fun t ht => all_40 (List.mem_cons_of_mem _ ht)
  · exact snap_wf rr_S1 shared_S1 (by decide) fun t ht => all_40 ht
  · exact snap_wf rr_S (frozen_shared frozen_S) (by decide)
      fun t ht => all_40 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; simp [ht])
  · exact snap_wf rr_S1' (frozen_shared frozen_S1) List.nodup_nil (fun _ h => absurd h List.not_mem_nil)

open Classical in
/-- The constructor's count: kept, unshared, its spend zero. -/
theorem replay_100 (m : Move) (hm : m.amountAt 0x100 = 0) {rc : Int} {sp : Nat} {l : List Ticket}
    (v : Cell) (hv : v = ⟨0, 0⟩) :
    (match (Snapshot.mk (cells rc sp) l).live 0x100 with
      | none => v.spent = 0 ∧ (Shared v.rc → Layout.rcSticky ≤ v.rc)
      | some u =>
          let n := m.amountAt 0x100
          (if n = 0 then
            (Shared u.rc → v.rc = 0 ∨ (Shared v.rc ∧ u.rc ≤ v.rc)) ∧
            (Shared v.rc → ¬ Shared u.rc → Layout.rcSticky ≤ v.rc)
          else Shared u.rc ∧ v.rc = wrap32 (u.rc - (n : Int))) ∧
          v.spent = if Frozen v.rc then
            (if Frozen u.rc then u.spent else 0) + n else 0) := by
  subst hv
  show (_ ∧ _)
  simp only [hm, ite_true]
  refine ⟨⟨fun h => absurd h not_shared_0, fun h => absurd h not_shared_0⟩, ?_⟩
  rw [ite_eq_right not_frozen_0]

/-- An ordinary-for-the-box motion (opening a ticket): the box's count and
spend kept, unfrozen. -/
theorem replay_open {t : Ticket} {l : List Ticket} :
    (Move.opens t).replay ⟨cells (S + 1) 0, l⟩ ⟨cells (S + 1) 0, t :: l⟩ := by
  refine ⟨rfl, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    simp only [Move.amountAt, ite_true]
    refine ⟨⟨fun _ => .inr ⟨shared_S1, Int.le_refl _⟩, fun _ h => absurd shared_S1 h⟩, ?_⟩
    rw [ite_eq_right not_frozen_S1]
  · exact replay_100 (rc := S + 1) (sp := 0) (l := l) _ rfl _ rfl

theorem replay_b2 : (Move.lands t1).replay x2 x3 := by
  refine ⟨⟨by simp [x2], by decide, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    have hn : (Move.lands t1).amountAt 0x40 = 1 := rfl
    simp only [hn]
    refine ⟨⟨shared_S1, by decide⟩, ?_⟩
    rw [ite_eq_left frozen_S, ite_eq_right not_frozen_S1]
  · exact replay_100 (rc := S + 1) (sp := 0) (l := [t0, t1]) _ rfl _ rfl

theorem replay_b3 : (Move.lands t0).replay x3 x4 := by
  refine ⟨⟨by simp [x3], by decide, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    have hn : (Move.lands t0).amountAt 0x40 = 1 := rfl
    simp only [hn]
    refine ⟨⟨frozen_shared frozen_S, by decide⟩, ?_⟩
    rw [ite_eq_left frozen_S1, ite_eq_left frozen_S]
  · exact replay_100 (rc := S) (sp := 1) (l := [t0]) _ rfl _ rfl

theorem hist_count : CountReplay hist := by
  refine ⟨hist_wf, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => absurd h not_frozen_S1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h not_frozen_0, fun _ => rfl⟩
  · rcases k with _ | _ | _ | _ | k
    · cases hx; cases hb; exact replay_open
    · cases hx; cases hb; exact replay_open
    · cases hx; cases hb; exact replay_b2
    · cases hx; cases hb; exact replay_b3
    · simp [hist] at hb

/-! ## The cuts agree with the run -/

theorem match_cells {rc : Int} {sp : Nat} {l : List Ticket} {g : GState}
    (hV : g.V.heap = (Vw rc gc).heap) (hD : g.D = [])
    (hp : (l.map Ticket.record).Perm (g.pend.filter reservedAdd)) :
    Snapshot.matches ⟨cells rc sp, l⟩ g := by
  refine ⟨fun a => ?_, hp⟩
  rw [hD, hV]
  simp only [List.not_mem_nil, ite_false]
  by_cases e : a = 0x40
  · subst e; rfl
  · by_cases e' : a = 0x100
    · subst e'; rfl
    · rw [heap_none e e']
      simp [cells, e, e']

theorem race_matches : ∀ (k : Nat) (x : Snapshot), hist.cuts[k]? = some x →
    x.matches (RunStep.last (r Rm m₀) (tr.take k)).g := by
  intro k x hx
  rcases k with _ | _ | _ | _ | _ | k
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · simp [hist, History.cuts] at hx

/-! ## The call's landing, raw -/

theorem setRcBytes_twice (rd : ByteReader) (x y : Int) :
    setRcBytes (setRcBytes rd x) y = setRcBytes rd y := by
  funext z
  simp only [setRcBytes]
  split <;> rfl

theorem refs_t0 : t0.refs = pInc := rfl

theorem rawR : RawLand A 0 t0 R2 R3 := by
  refine ⟨by decide, countWord_Vw _ _ gc_extent rr_S, apart_Vw _ _ gc_extent, ?_, R2a, ?_, ?_⟩
  · refine ⟨RelySteps.box S, rfl, ?_, ?_, ?_⟩
    · show Vw (S - 1) gc = { Vw S gc with heap := (Vw S gc).heap.setRc 0x40 (wrap32 (S - 1)) }
      rw [show wrap32 (S - 1) = S - 1 by decide, GetSplit.setRc_Vw]; rfl
    · show WritesOnly R2.rd (setRcBytes (setRcBytes R2.rd S) (S - 1)) 0x40 4
      rw [setRcBytes_twice]; exact setRcBytes_writes _ _
    · show BytesAt (setRcBytes (setRcBytes R2.rd S) (S - 1)) 0x40 (rcBytes (wrap32 (S - 1)))
      rw [show wrap32 (S - 1) = S - 1 by decide]; exact setRcBytes_at _ _
  · rw [refs_t0]; exact primR2
  · rfl

/-! ## The race replayed -/

theorem race_replay : Replay C hist [] (r Rm m₀) tr := by
  refine ⟨hist_count, rfl, GRunS.entryOK_nil _, race_matches, fun k x b st hx hb hst => ?_⟩
  rcases k with _ | _ | _ | _ | k
  · cases hx; cases hb; cases hst
    exact ⟨rfl, envC1, ⟨fun h => by simp [Ticket.ofCall, t1, C] at h, Ticket.not_ofCallGet rfl⟩, checkT1⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht ho => ?_, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl, fun ⟨_, hw, _⟩ => by simp [tr, RunStep.last, r, R0, Rm, GState.writers, PendingOp.writer?] at hw,
      by decide, rfl, checkR, own_checkR⟩
    simp only [x1, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; cases ho
  · cases hx; cases hb; cases hst
    exact ⟨rfl, envT1, ⟨fun h => by simp [Ticket.ofCall, t1, C] at h, Ticket.not_ofCallGet rfl⟩, .inl ⟨rfl, rfl, landT1⟩⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht _ => ⟨t0, rfl, ?_⟩, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl,
      fun ⟨_, hw, _⟩ => by
        simp [tr, RunStep.last, r, R2, R1, TempRunS.R1a, R0, Rm, GState.writers, PendingOp.writer?] at hw, rfl, rfl, rfl,
      GState.callIdle_nil rfl, rawR, rfl, access R2, rfl⟩
    simp only [x3, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; rfl
  · simp [hist] at hb

/-- **Two real landings**: thread 1's and the call's, each on the box. -/
theorem race_lands : hist.blocks.map Block.motion = [.opens t1, .opens t0, .lands t1, .lands t0] ∧
    (hist.blocks.filter fun b => match b.motion with | .lands _ => true | _ => false).length = 2 :=
  ⟨rfl, rfl⟩

/-! ## The budget and the headroom at every cut -/

theorem budget_cells {rc : Int} {sp : Nat} {l : List Ticket} (hl : ∀ t ∈ l, t.target = 0x40)
    (hb : sp + (l.map literalWeight).sum ≤ headroomIncs * Layout.rcIncMax) :
    ∀ a v, cells rc sp a = some v →
      v.spent + ((l.filter fun t => t.target == a).map literalWeight).sum ≤
        headroomIncs * Layout.rcIncMax := by
  intro a v hv
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [List.filter_eq_self.mpr fun t ht => by simp [hl t ht]]; exact hb
  · rw [List.filter_eq_nil_iff.mpr fun t ht => by simp [hl t ht]]
    simp [headroomIncs, Layout.rcIncMax]

theorem race_budget : EpisodeBudget literalWeight hist := by
  intro x hx
  simp only [hist, History.cuts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
  have h40 : ∀ t ∈ [t0, t1], t.target = 0x40 := fun t ht => (all_40 ht).2
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact budget_cells (fun _ h => absurd h List.not_mem_nil) (by decide)
  · exact budget_cells (fun t ht => h40 t (List.mem_cons_of_mem _ ht)) (by decide)
  · exact budget_cells h40 (by decide)
  · exact budget_cells (fun t ht => by rw [List.mem_singleton.mp ht]; rfl) (by decide)
  · exact budget_cells (fun _ h => absurd h List.not_mem_nil) (by decide)

/-- `Headroom` on the race's heaps: the box's count at least
`LEAN_RC_STICKY - 1`, at most two stale checks in flight, no pending
increment or release in the ledger. -/
theorem headroom_Vw {rc : Int} (h0 : S - 1 ≤ rc) (h1 : rc ≤ S + 1) {L : List InFlight} {D : List Nat}
    {st : Nat → Nat} (hst : st 0x40 ≤ 2) (hi : L.count (.incPending 0x40) = 0)
    (hd : L.count (.decPending 0x40) = 0) :
    Headroom (Vw rc gc).heap L D st := by
  intro a o ho _ hneg _
  rcases Vw_eq ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hi, hd]
    have : (Layout.rcIncMax * st 0x40 : Nat) ≤ 2 * Layout.rcIncMax := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hst
    simp only [RelySteps.box, S, Layout.rcSticky, Layout.rcStickyDrop, Layout.intMin, headroomIncs,
      Layout.rcIncMax] at *
    refine ⟨by omega, fun _ => by omega⟩
  · exact absurd hneg (by decide)

theorem race_headroom : ∀ k ≤ tr.length, let g := (RunStep.last (r Rm m₀) (tr.take k)).g
    Headroom g.V.heap g.L g.D g.pendStale := by
  intro k hk
  rcases k with _ | _ | _ | _ | _ | k
  · exact headroom_Vw (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact headroom_Vw (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact headroom_Vw (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact headroom_Vw (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact headroom_Vw (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [tr] at hk

/-- The discipline at the race's start: the call holds the box's one
reference, nothing in flight. -/
theorem race_disc₀ : Discipline Q hf (r Rm m₀) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨GlobalInv.globalCount_of_check (l := lw (S + 1) gc) (hl := [(0x40, 1)]) (L := LS (S + 1))
    (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by simp [r, m₀, Rm]
  committed := RunState.committed_of_nil rfl fun q => by simp [r, m₀, Rm]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := ledgerWF_LS Rm (S + 1) (by decide) 0x40 (fun x hx => by
    simp only [Rm, LS, List.mem_cons, List.not_mem_nil, or_false] at hx; exact .inl hx)
    fun _ _ h => absurd h (by decide)
  sharedClosed := GState.sharedClosed_of_ofList (lw (S + 1) gc)
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [r, Rm, LS])
  pendingEdge := .of_nil (by simp [r, Rm]) fun _ _ => by simp [r, Rm, LS]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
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

theorem race_disc : DisciplineS C.Q C.P C.hf [] (r Rm m₀) :=
  (DisciplineS.iff_nil rfl).mpr (race_disc₀.monoP fun _ h => h.elim)

theorem race_ledger : ReleaseLedger (r Rm m₀) tr := by
  intro k hk g a
  have hL : g.L = LS (S + 1) := by
    rcases k with _ | _ | _ | _ | _ | k
    all_goals rfl
  rw [hL]
  simp [LS]

/-- **`headroomAt` on the race**: its premises hold, its conclusion is
`Headroom` at every cut. -/
theorem race_headroomAt : ∀ k ≤ tr.length, let g := (RunStep.last (r Rm m₀) (tr.take k)).g
    Headroom g.V.heap g.L g.D g.pendStale :=
  headroomAt race_replay race_budget race_disc (fun _ h => h) (fun _ h => h.elim) race_ledger

/-- **The sequencing witness recovered** from the replay. -/
theorem race_seq : GRunS.Seq A [] Q Q Q 0 hf [] (r Rm m₀) tr :=
  seq race_replay (landingInBand_of_budget hist_count (fun _ => literalWeight_ge) race_budget)

/-- **The crossing**: thread 1's landing from `LEAN_RC_STICKY + 1` is
charged its whole amount, 1, the deficit it leaves 0. -/
theorem race_crossing : (1 : Nat) = t1.amount ∧ deficit S < 1 ∧ ((1 : Nat) : Int) - deficit S = (S + 1) - S := by
  obtain ⟨h1, h2, h3⟩ := Move.replay_crossing (x := x2) (y := x3) (u := ⟨S + 1, 0⟩) (v := ⟨S, 1⟩)
    replay_b2 rfl rfl rfl (by decide) (by decide) not_frozen_S1 frozen_S
  exact ⟨h1.symm, h2, h3⟩

/-- **After it**, the call's landing keeps the spend one above the deficit. -/
theorem race_after : x4.live 0x40 = some ⟨S - 1, 2⟩ ∧ deficit (S - 1) + 1 = 2 :=
  ⟨rfl, by rw [deficit_S1]⟩

/-! ## Over budget: the budget fails, and so does `Headroom` -/

/-- A count low in the frozen band: one above `LEAN_RC_STICKY` less the
budget, `headroomIncs` maximal increments. -/
def rcLow : Int := S - headroomIncs * Layout.rcIncMax + 1

theorem frozen_low : Frozen rcLow := by
  refine ⟨?_, ?_⟩ <;> simp only [rcLow, S, Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, headroomIncs,
    Layout.rcIncMax] <;> omega

theorem deficit_low : deficit rcLow = headroomIncs * Layout.rcIncMax - 1 := by
  unfold deficit
  rw [ite_eq_left frozen_low]
  simp only [rcLow, S, headroomIncs, Layout.rcIncMax]
  omega

/-- The box at `rcLow`, thread 1's stale check of it in flight. -/
def gO : GState :=
  ⟨Vw rcLow gc, rdR rcLow, GlobalInv.heldOf [(0x40, 1)], LS rcLow, [], [], [], [], [], [.staleCheck 1 0x40]⟩

/-- Its cut, the box charged its deficit. -/
def xO : Snapshot := ⟨cells rcLow (headroomIncs * Layout.rcIncMax - 1), [t1]⟩

def histO : History := ⟨xO, []⟩

theorem rr_low : RcRange rcLow := by
  unfold RcRange; simp only [rcLow, S, Layout.rcSticky, Layout.intMin, Layout.intMax, headroomIncs,
    Layout.rcIncMax]; omega

theorem histO_count : CountReplay histO := by
  refine ⟨fun x hx => ?_, fun a v hv => ?_, fun k x b _ hb => by cases k <;> cases hb⟩
  · simp only [histO, History.cuts, List.map, List.mem_singleton] at hx
    subst hx
    exact snap_wf rr_low (frozen_shared frozen_low) (by decide) fun t ht => all_40 (by
      rw [List.mem_singleton.mp ht]; simp)
  · rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun _ => ?_, fun h => absurd frozen_low h⟩
      simp only [rcLow, S, headroomIncs, Layout.rcIncMax]; omega
    · exact ⟨fun h => absurd h not_frozen_0, fun _ => rfl⟩

/-- **A replayed cut**: the history (its entry spend the deficit,
`deficit_low`) replays the state `gO`. -/
theorem over_replay : Replay C histO [] (r gO m₀) [] :=
  ⟨histO_count, rfl, GRunS.entryOK_nil _, fun k x hx => by
    rcases k with _ | k
    · cases hx; exact match_cells rfl rfl (by decide)
    · simp [histO, History.cuts] at hx,
   fun k x b st _ hb _ => by cases k <;> cases hb⟩

/-- **Over budget**: the deficit and the stale check's maximal increment
exceed `headroomIncs` maximal increments. -/
theorem over_not_budget : ¬ EpisodeBudget literalWeight histO := by
  intro h
  have := h xO (List.mem_singleton_self _) 0x40 _ rfl
  simp [xO, t1, literalWeight, headroomIncs, Layout.rcIncMax] at this

/-- **`Headroom` fails** at the same state. -/
theorem over_not_headroom : ¬ Headroom gO.V.heap gO.L gO.D gO.pendStale := by
  intro h
  have h1 := (h 0x40 (RelySteps.box rcLow) rfl List.not_mem_nil (by decide) (by decide)).1
  have h2 : gO.pendStale 0x40 = 1 := by decide
  have h3 : gO.L.count (.incPending 0x40) = 0 := by decide
  rw [h2, h3] at h1
  simp only [RelySteps.box, rcLow, S, Layout.rcSticky, Layout.intMin, headroomIncs, Layout.rcIncMax] at h1
  omega

/-! ## (i) The entry spend above the deficit, after a crossing -/

/-- Thread 1's maximal stale check, crossing `LEAN_RC_STICKY + 1`. -/
def tc : Ticket := ⟨1, 0x40, Layout.rcIncMax, .staleCheck 1 0x40, none⟩

/-- An acquisition of one. -/
def ta1 : Ticket := ⟨0, 0x40, 1, .acquire 0x40 1 (.parked 0x100), none⟩

/-- `headroomIncs - 1` further stale checks of the box. -/
def stales : List Ticket :=
  (List.range (headroomIncs - 1)).map fun i => ⟨i + 2, 0x40, 1, .staleCheck 2 0x40, none⟩

def others : List Ticket := ta1 :: stales

def rcX : Int := S + 1 - Layout.rcIncMax

theorem frozen_X : Frozen rcX := by
  refine ⟨?_, ?_⟩ <;> simp only [rcX, S, Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] <;>
    omega

theorem deficit_X : deficit rcX = Layout.rcIncMax - 1 := by
  unfold deficit
  rw [ite_eq_left frozen_X]
  simp only [rcX, S, Layout.rcIncMax]
  omega

/-- Before the crossing: the box at `LEAN_RC_STICKY + 1`, unfrozen. -/
def y0 : Snapshot := ⟨cells (S + 1) 0, tc :: others⟩
/-- After it: the box frozen at `rcX`, charged the whole amount. -/
def y1 : Snapshot := ⟨cells rcX Layout.rcIncMax, others⟩

/-- The crossing as a history. -/
def histC : History := ⟨y0, [⟨.lands tc, none, y1⟩]⟩

/-- The history entered after the crossing, at the spend the crossing
incurred. -/
def histR : History := ⟨y1, []⟩

theorem stales_mem {t : Ticket} (ht : t ∈ stales) : t.WF ∧ t.target = 0x40 := by
  simp only [stales, List.mem_map] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact ⟨⟨Nat.one_pos, (by decide : (1 : Nat) ≤ Layout.rcIncMax), rfl⟩, rfl⟩

theorem others_mem {t : Ticket} (ht : t ∈ others) : t.WF ∧ t.target = 0x40 := by
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨⟨by decide, by decide, rfl, rfl, rfl⟩, rfl⟩
  · exact stales_mem ht

theorem stales_ids : (stales.map Ticket.id) = (List.range (headroomIncs - 1)).map (· + 2) := by
  simp [stales, List.map_map, Function.comp_def]

theorem stales_id_ge {n : Nat} (h : n ∈ stales.map Ticket.id) : 2 ≤ n := by
  rw [stales_ids] at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
  omega

theorem stales_nodup : (stales.map Ticket.id).Nodup := by
  rw [stales_ids]
  exact List.Pairwise.map (· + 2) (fun _ _ h e => h (Nat.add_right_cancel e)) List.nodup_range

theorem others_nodup : (others.map Ticket.id).Nodup :=
  List.nodup_cons.mpr ⟨fun h => absurd (stales_id_ge h) (by decide), stales_nodup⟩

theorem y0_nodup : ((tc :: others).map Ticket.id).Nodup := by
  refine List.nodup_cons.mpr ⟨fun h => ?_, others_nodup⟩
  rcases List.mem_cons.mp h with h | h
  · cases h
  · exact absurd (stales_id_ge h) (by decide)

theorem stales_weight : (stales.map literalWeight).sum = (headroomIncs - 1) * Layout.rcIncMax := by
  have : stales.map literalWeight = List.replicate (headroomIncs - 1) Layout.rcIncMax := by
    simp only [stales, List.map_map]
    rw [show (literalWeight ∘ fun i : Nat => (⟨i + 2, 0x40, 1, .staleCheck 2 0x40, none⟩ : Ticket)) =
      fun _ => Layout.rcIncMax from rfl, List.map_const', List.length_range]
  rw [this, List.sum_replicate_nat]

theorem others_weight : (others.map literalWeight).sum = (headroomIncs - 1) * Layout.rcIncMax + 1 := by
  have : literalWeight ta1 = 1 := rfl
  rw [show others = ta1 :: stales from rfl, List.map_cons, List.sum_cons, stales_weight, this, Nat.add_comm]

theorem others_filter : others.filter (fun t => t.target == 0x40) = others :=
  List.filter_eq_self.mpr fun t ht => by simp [(others_mem ht).2]

theorem rr_X : RcRange rcX := by
  unfold RcRange; simp only [rcX, S, Layout.rcSticky, Layout.intMin, Layout.intMax, Layout.rcIncMax]; omega

theorem y1_wf : y1.WF :=
  snap_wf rr_X (frozen_shared frozen_X) others_nodup fun _ ht => others_mem ht

theorem replay_cross : (Move.lands tc).replay y0 y1 := by
  refine ⟨⟨List.mem_cons_self .., (List.erase_cons_head tc others).symm, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    have hn : (Move.lands tc).amountAt 0x40 = Layout.rcIncMax := rfl
    simp only [hn]
    refine ⟨⟨shared_S1, by decide⟩, ?_⟩
    rw [ite_eq_left frozen_X, ite_eq_right not_frozen_S1]; rfl
  · exact replay_100 (rc := S + 1) (sp := 0) (l := tc :: others) _ rfl _ rfl

/-- The crossing is a count replay. -/
theorem histC_count : CountReplay histC := by
  refine ⟨fun x hx => ?_, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · simp only [histC, History.cuts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact snap_wf rr_S1 shared_S1 y0_nodup fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨⟨by decide, by decide, rfl⟩, rfl⟩
        · exact others_mem ht
    · exact y1_wf
  · rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => absurd h not_frozen_S1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h not_frozen_0, fun _ => rfl⟩
  · rcases k with _ | k
    · cases hx; cases hb; exact replay_cross
    · simp [histC] at hb

/-- **The real spend is above the deficit, by the crossing**
(`Move.replay_crossing`): the crossing charged the whole amount,
`LEAN_RC_INC_MAX`, the deficit it leaves one less. -/
theorem cross_real_spend : Layout.rcIncMax = tc.amount ∧ deficit rcX < Layout.rcIncMax ∧
    deficit rcX = Layout.rcIncMax - 1 := by
  obtain ⟨h1, h2, -⟩ := Move.replay_crossing (x := y0) (y := y1) (u := ⟨S + 1, 0⟩)
    (v := ⟨rcX, Layout.rcIncMax⟩) replay_cross rfl rfl rfl (by decide) (by decide) not_frozen_S1 frozen_X
  exact ⟨h1.symm, h2, deficit_X⟩

/-- The history entered at the real spend meets the entry premise. -/
theorem histR_count : CountReplay histR := by
  refine ⟨fun x hx => ?_, fun a v hv => ?_, fun k x b _ hb => by cases k <;> cases hb⟩
  · simp only [histR, History.cuts, List.map, List.mem_singleton] at hx
    subst hx; exact y1_wf
  · rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun _ => ?_, fun h => absurd frozen_X h⟩
      simp only [rcX, S, Layout.rcIncMax]; omega
    · exact ⟨fun h => absurd h not_frozen_0, fun _ => rfl⟩

/-- **At the real spend, the budget fails** by one. -/
theorem cross_not_budget : ¬ EpisodeBudget literalWeight histR := by
  intro h
  have := h y1 (List.mem_singleton_self _) 0x40 _ rfl
  rw [show y1.opened = others from rfl, others_filter, others_weight] at this
  simp only [headroomIncs, Layout.rcIncMax] at this
  omega

theorem ofDeficit_y1 : histR.ofDeficit.entry = ⟨cells rcX (Layout.rcIncMax - 1), others⟩ := by
  show Snapshot.ofDeficit y1 = _
  unfold Snapshot.ofDeficit
  congr 1
  funext a
  simp only [y1, cells]
  split
  · simp [deficit_X]
  · split
    · simp only [Option.map_some]
      unfold deficit; rw [ite_eq_right not_frozen_0]
    · rfl

/-- **At the deficit, it is a count replay and the budget passes**, with no
room to spare. -/
theorem cross_budget_deficit : CountReplay histR.ofDeficit ∧ EpisodeBudget literalWeight histR.ofDeficit := by
  have he := ofDeficit_y1
  refine ⟨⟨fun x hx => ?_, Snapshot.ofDeficit_entrySpend _, fun k x b _ hb => by cases k <;> cases hb⟩, ?_⟩
  · simp only [History.ofDeficit, histR, History.cuts, List.map, List.mem_singleton] at hx
    subst hx
    show Snapshot.WF histR.ofDeficit.entry
    rw [he]
    exact snap_wf rr_X (frozen_shared frozen_X) others_nodup fun _ ht => others_mem ht
  · intro x hx
    simp only [History.ofDeficit, histR, History.cuts, List.map, List.mem_singleton] at hx
    subst hx
    show ∀ a v, (histR.ofDeficit.entry).live a = some v → _
    rw [he]
    refine budget_cells (l := others) (fun t ht => (others_mem ht).2) ?_
    rw [others_weight]
    simp only [headroomIncs, Layout.rcIncMax]
    omega

/-! ## (ii) A spend below the deficit, rejected -/

def xB : Snapshot := ⟨cells (S - 1) 0, []⟩

/-- **Rejected**: the box at `LEAN_RC_STICKY - 1` (deficit 1) charged
nothing fails the entry premise, so no count replay enters there, and
the spend invariant fails. -/
theorem below_rejected : ¬ CountReplay ⟨xB, []⟩ ∧ ¬ SpendInv xB ∧ deficit (S - 1) = 1 := by
  refine ⟨fun h => ?_, fun h => ?_, deficit_S1⟩
  · have := (h.2.1 0x40 _ rfl).1 frozen_S1
    exact absurd this (by decide)
  · have := h 0x40 _ rfl (frozen_shared frozen_S1)
    exact absurd this (by decide)

/-! ## (iii) Exact: begun at `LEAN_RC_STICKY` with no spend, only landings since -/

def ua : Ticket := ⟨0, 0x40, 1, .staleCheck 0 0x40, none⟩
def ub : Ticket := ⟨1, 0x40, 1, .staleCheck 1 0x40, none⟩

theorem frozen_S2 : Frozen (S - 2) := ⟨by decide, by decide⟩
theorem rr_S2 : RcRange (S - 2) := by unfold RcRange; decide

theorem deficit_S2 : deficit (S - 2) = 2 := by
  unfold deficit; rw [ite_eq_left frozen_S2]; decide

def z0 : Snapshot := ⟨cells S 0, [ua, ub]⟩
def z1 : Snapshot := ⟨cells (S - 1) 1, [ub]⟩
def z2 : Snapshot := ⟨cells (S - 2) 2, []⟩

def histE : History := ⟨z0, [⟨.lands ua, none, z1⟩, ⟨.lands ub, none, z2⟩]⟩

theorem uab_mem {t : Ticket} (ht : t ∈ [ua, ub]) : t.WF ∧ t.target = 0x40 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact ⟨⟨by decide, by decide, rfl⟩, rfl⟩

theorem replay_e1 : (Move.lands ua).replay z0 z1 := by
  refine ⟨⟨by simp [z0], by decide, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    have hn : (Move.lands ua).amountAt 0x40 = 1 := rfl
    simp only [hn]
    refine ⟨⟨frozen_shared frozen_S, by decide⟩, ?_⟩
    rw [ite_eq_left frozen_S1, ite_eq_left frozen_S]
  · exact replay_100 (rc := S) (sp := 0) (l := [ua, ub]) _ rfl _ rfl

theorem replay_e2 : (Move.lands ub).replay z1 z2 := by
  refine ⟨⟨by simp [z1], by decide, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    have hn : (Move.lands ub).amountAt 0x40 = 1 := rfl
    simp only [hn]
    refine ⟨⟨frozen_shared frozen_S1, by decide⟩, ?_⟩
    rw [ite_eq_left frozen_S2, ite_eq_left frozen_S1]
  · exact replay_100 (rc := S - 1) (sp := 1) (l := [ub]) _ rfl _ rfl

theorem exact_replay : CountReplay histE := by
  refine ⟨fun x hx => ?_, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · simp only [histE, History.cuts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact snap_wf rr_S (frozen_shared frozen_S) (by decide) fun t ht => uab_mem ht
    · exact snap_wf rr_S1' (frozen_shared frozen_S1) (by decide) fun t ht =>
        uab_mem (List.mem_cons_of_mem _ ht)
    · exact snap_wf rr_S2 (frozen_shared frozen_S2) List.nodup_nil fun _ h => absurd h List.not_mem_nil
  · rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => by decide, fun h => absurd frozen_S h⟩
    · exact ⟨fun h => absurd h not_frozen_0, fun _ => rfl⟩
  · rcases k with _ | _ | k
    · cases hx; cases hb; exact replay_e1
    · cases hx; cases hb; exact replay_e2
    · simp [histE] at hb

/-- **Exact**: the entry is its own least instance (`History.ofDeficit`),
and each landing keeps the box's spend its deficit (`Move.replay_exact`):
1 at `LEAN_RC_STICKY - 1`, 2 at `LEAN_RC_STICKY - 2`. -/
theorem exact_spend : histE.ofDeficit.entry.live 0x40 = histE.entry.live 0x40 ∧
    (1 : Nat) = deficit (S - 1) ∧ (2 : Nat) = deficit (S - 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show histE.ofDeficit.entry = z0.ofDeficit from rfl, Snapshot.ofDeficit_live (rfl : z0.live 0x40 = _)]
    rw [deficit_S]; rfl
  · exact Move.replay_exact (x := z0) (y := z1) (u := ⟨S, 0⟩) (v := ⟨S - 1, 1⟩) replay_e1 rfl rfl rfl
      (by decide) (by decide) frozen_S deficit_S.symm
  · exact Move.replay_exact (x := z1) (y := z2) (u := ⟨S - 1, 1⟩) (v := ⟨S - 2, 2⟩) replay_e2 rfl rfl rfl
      (by decide) (by decide) frozen_S1 deficit_S1.symm

end LeanObjectModelTests.EpisodeReplay
