/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel.SizedHeadroom
import LeanObjectModelTests.ReplayReads

/-!
# Tests: the episode budget from a sized workload (SIZED-HEADROOM)

- **The race sized** (`race_ticketMatch`, `race_sized`,
  `race_budget_sized`): `EpisodeReplay`'s race through real witnesses: its
  count replay (`hist_count`), the coherent witness with one open check
  per actor (`wRace`, `wRace_coherent`, `wRace_one`), and an all-ticket
  match (thread 1's ticket to its record, the call's to the call's). With
  no entry credit the workload is sized (`TicketWitnessMatch.sized_of_small`), so the
  budget holds (`episodeBudget_of_sized`). The match projects to the
  call's (`race_projects`, through `race_replay`), its check and landing
  one record.
- **Over budget, rejected** (`over_ticketMatch`, `over_counts`,
  `over_not_sized`): `EpisodeReplay`'s replayed cut low in the frozen band
  (`over_replay`), its stale check matched to a witness record with a
  passing source and no landing. Any credits fitting the entry spend
  (`EntryFits`) fail `Sized`: the one cut counts no landed actor and one
  open one, over the entry's cap of `headroomIncs` maximal increments
  less one.
- **4095 successive incarnations** (`histI`, `wI`, `mI`): stated at the
  `CountReplay` layer, not as `GState` `Headroom`. Thread 1's
  incarnations, one at a time, each opening and landing one maximal
  increment on one count from `LEAN_RC_STICKY + 1`, each check reading the
  first modification. A count replay (`histI_count`), a coherent witness
  with one open check per actor (`wI_coherent`, `wI_one`), and an
  all-ticket match (`mI`); every landing in band (`histI_inBand`), the
  spend invariant at every cut (`histI_spendInv`), the final count
  `LEAN_RC_STUCK_ST + 1` (`histI_final`). The episode budget fails before
  the last landing (`histI_not_budget`: 4094 landed actors and one open),
  so no credits size it (`histI_not_sized`).
-/

namespace LeanObjectModelTests.SizedHeadroom

open LeanObjectModel LeanObjectModel.EpisodeReplay LeanObjectModelTests
open LeanObjectModel.ActorWitness
open LeanObjectModelTests.EpisodeReplay
open LeanObjectModelTests.ReplayReads
open LeanObjectModelTests.StaleInc (S)

/-! ## The race sized -/

/-- The race's tickets matched: the call's (`t0`) to `cCall`, thread 1's
(`t1`) to `cT1`. -/
def race_ticketMatch : TicketWitnessMatch C hist wRace where
  birth := race_match.birth
  modAt := race_match.modAt
  cut := race_match.cut
  sameLife := race_match.sameLife
  modMono := race_match.modMono
  frozenWrites := race_match.frozenWrites
  incarnation := 0
  index _ t := if t.id = 0 then 0 else 1
  openRecord k x t hx ht := by
    rcases k with _ | _ | _ | _ | _ | k
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx
      simp only [x1, List.mem_singleton] at ht
      subst ht
      exact ⟨cT1, rfl, rfl, rfl, rfl, fun p j h => by cases h; decide⟩
    · cases hx
      simp only [x2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨cCall, rfl, rfl, rfl, rfl, fun p j h => by cases h; decide⟩
      · exact ⟨cT1, rfl, rfl, rfl, rfl, fun p j h => by cases h; decide⟩
    · cases hx
      simp only [x3, List.mem_singleton] at ht
      subst ht
      exact ⟨cCall, rfl, rfl, rfl, rfl, fun p j h => by cases h; decide⟩
    · cases hx; simp [x4] at ht
    · simp [hist, History.cuts] at hx
  keep _ _ _ _ _ _ _ _ := rfl
  openActors k x t u c d hx ht hu htu _ hc hd := by
    rcases k with _ | _ | _ | _ | _ | k
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx
      simp only [x1, List.mem_singleton] at ht hu
      exact absurd (ht.trans hu.symm) htu
    · cases hx
      simp only [x2, List.mem_cons, List.not_mem_nil, or_false] at ht hu
      rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
      · exact absurd rfl htu
      · cases hc; cases hd; decide
      · cases hc; cases hd; decide
      · exact absurd rfl htu
    · cases hx
      simp only [x3, List.mem_singleton] at ht hu
      exact absurd (ht.trans hu.symm) htu
    · cases hx; simp [x4] at ht
    · simp [hist, History.cuts] at hx
  opening j b t hb hm := by
    rcases j with _ | _ | _ | _ | j
    · cases hb; cases hm
      exact ⟨cT1, rfl, rfl, fun r h => by cases h⟩
    · cases hb; cases hm
      exact ⟨cCall, rfl, rfl, fun r h => by cases h; exact ⟨rfl, _, rfl, rfl⟩⟩
    · cases hb; cases hm
    · cases hb; cases hm
    · simp [hist] at hb
  landing l b t hb hm := by
    rcases l with _ | _ | _ | _ | l
    · cases hb; cases hm
    · cases hb; cases hm
    · cases hb; cases hm
      exact ⟨cT1, 1, rfl, rfl, rfl, rfl, fun h => by cases h⟩
    · cases hb; cases hm
      exact ⟨cCall, 1, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · simp [hist] at hb

/-- No entry credit. -/
def noCredit : WorkloadCredits := ⟨fun _ => 0⟩

theorem race_entryFits : race_ticketMatch.EntryFits noCredit := by
  intro a v hv hf
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hf not_frozen_S1
  · exact absurd hf not_frozen_0

theorem race_sized : race_ticketMatch.Sized noCredit :=
  race_ticketMatch.sized_of_small noCredit (cap := 0) (fun _ => Nat.le_refl _) fun x hx => by
    simp only [hist, History.cuts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The race's budget, from its sized workload.** -/
theorem race_budget_sized : EpisodeBudget literalWeight hist :=
  episodeBudget_of_sized hist_count race_ticketMatch wRace_coherent wRace_one noCredit
    race_entryFits race_sized

/-- **The match projects to the call's**: the call's check's record and its
landing's are `cCall`'s, one record. -/
theorem race_projects :
    (race_ticketMatch.toCallWitnessMatch race_replay).record 1 = 0 ∧
      (race_ticketMatch.toCallWitnessMatch race_replay).record 3 = 0 ∧
      ∃ (c : CheckedAdd) (src : Modification) (p : Nat),
        wRace.checks[(race_ticketMatch.toCallWitnessMatch race_replay).record 1]? = some c ∧
        (wRace.mo c.target)[c.source]? = some src ∧ src.rc = S + 1 ∧
        c.land = some (p, (race_ticketMatch.toCallWitnessMatch race_replay).modAt 4 c.target.addr) := by
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨c, src, p, hc, -, hs, hrc, hland, -⟩ :=
    race_replay.callCheckLand (race_ticketMatch.toCallWitnessMatch race_replay) wRace_coherent
      (j := 1) (l := 3) (by decide) rfl rfl rfl rfl fun k bk h1 h2 hb => by
        obtain rfl : k = 2 := by omega
        cases hb; rfl
  exact ⟨c, src, p, hc, hs, hrc, hland⟩

/-! ## Over budget, rejected -/

/-- Thread 1's stale check of the low box: a passing source, the box's
first modification, and no landing. -/
def cO : CheckedAdd := ⟨thread1, o40, 1, 0, 0, none⟩

/-- The box's modifications: a passing count, then its count at the cut. -/
def moO : List Modification := [⟨S + 1, none⟩, ⟨rcLow, none⟩]

def wO : C11Witness :=
  ⟨fun o => if o = o40 then moO else if o = o100 then [⟨0, none⟩] else [], [cO]⟩

theorem wO_coherent : Coherent wO := by
  intro c hc
  simp only [wO, List.mem_singleton] at hc
  subst hc
  refine ⟨by decide, by decide, ⟨_, rfl, by decide⟩, fun k w p hk hw _ => ?_, fun p k hl => by cases hl⟩
  have hm : w ∈ moO := List.mem_of_getElem? hk
  simp only [moO, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> cases hw

theorem wO_one : oneOpenCheck wO := fun _ _ =>
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_refl _)

def over_ticketMatch : TicketWitnessMatch C histO wO where
  birth _ _ := 0
  modAt _ a := if a = 0x40 then 1 else 0
  cut k x a v hx hv := by
    rcases k with _ | k
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨rcLow, none⟩, rfl, rfl⟩
      · exact ⟨⟨0, none⟩, rfl, rfl⟩
    · simp [histO, History.cuts] at hx
  sameLife _ _ _ _ _ _ _ hb := by simp [histO] at hb
  modMono _ _ _ _ _ _ _ hb := by simp [histO] at hb
  frozenWrites _ _ _ _ _ _ _ hb := by simp [histO] at hb
  incarnation := 0
  index _ _ := 0
  openRecord k x t hx ht := by
    rcases k with _ | k
    · cases hx
      change t ∈ [t1] at ht
      rw [List.mem_singleton] at ht
      subst ht
      exact ⟨cO, rfl, rfl, rfl, rfl, fun p j h => by cases h⟩
    · simp [histO, History.cuts] at hx
  keep _ _ _ _ _ hy := by simp [histO, History.cuts] at hy
  openActors k x t u _ _ hx ht hu htu := by
    rcases k with _ | k
    · cases hx
      change t ∈ [t1] at ht
      change u ∈ [t1] at hu
      rw [List.mem_singleton] at ht hu
      exact absurd (ht.trans hu.symm) htu
    · simp [histO, History.cuts] at hx
  opening _ _ _ hb := by simp [histO] at hb
  landing _ _ _ hb := by simp [histO] at hb

/-- **The one cut's counts**: no landed actor, one open one (thread 1),
and the entry's cap at least the supplied spend, `headroomIncs` maximal
increments less one. -/
theorem over_counts (p : WorkloadCredits) (he : over_ticketMatch.EntryFits p) :
    over_ticketMatch.landedActors 0 0x40 = [] ∧ over_ticketMatch.openActorsAt 0 xO 0x40 = [thread1] ∧
      distinctCount [thread1] = 1 ∧
      headroomIncs * Layout.rcIncMax - 1 ≤ p.entryCap o40 := by
  refine ⟨?_, rfl, rfl, he 0x40 _ rfl frozen_low⟩
  unfold TicketWitnessMatch.landedActors landedBlocks
  split <;> rfl

/-- **Rejected**: no credits fitting the entry spend size the over-budget
cut. -/
theorem over_not_sized (p : WorkloadCredits) (he : over_ticketMatch.EntryFits p) :
    ¬ over_ticketMatch.Sized p := fun hs =>
  over_not_budget (episodeBudget_of_sized histO_count over_ticketMatch wO_coherent wO_one p he hs)

/-! ## 4095 successive incarnations, at the `CountReplay` layer -/

/-- The incarnations: one more than `headroomIncs`. -/
def nI : Nat := headroomIncs + 1

/-- The count after `i` landings. -/
def rcI (i : Nat) : Int := S + 1 - (i : Int) * (Layout.rcIncMax : Int)

/-- The box after `i` landings: its count, its spend `i` maximal
increments. -/
def cellsI (i : Nat) : Nat → Option Cell := fun a =>
  if a = 0x40 then some ⟨rcI i, i * Layout.rcIncMax⟩ else none

/-- Incarnation `i`'s ticket: a maximal stale check of thread 1. -/
def tkI (i : Nat) : Ticket := ⟨i, 0x40, Layout.rcIncMax, .staleCheck 1 0x40, none⟩

/-- The cuts: after `i` landings, then with incarnation `i`'s ticket open. -/
def cutI (k : Nat) : Snapshot :=
  ⟨cellsI (k / 2), if k % 2 = 0 then [] else [tkI (k / 2)]⟩

def motionI (k : Nat) : Move :=
  if k % 2 = 0 then .opens (tkI (k / 2)) else .lands (tkI (k / 2))

def blockI (k : Nat) : Block := ⟨motionI k, none, cutI (k + 1)⟩

/-- **The history**: every block another thread's (incarnation `k / 2` of
thread 1), opening and landing in turn. -/
def histI : History := ⟨cutI 0, (List.range (2 * nI)).map blockI⟩

theorem cutI_even (i : Nat) : cutI (2 * i) = ⟨cellsI i, []⟩ := by
  have h1 : 2 * i / 2 = i := by omega
  have h2 : 2 * i % 2 = 0 := by omega
  simp only [cutI, h1, h2, ite_true]

theorem cutI_odd (i : Nat) : cutI (2 * i + 1) = ⟨cellsI i, [tkI i]⟩ := by
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  simp [cutI, h1, h2]

theorem motionI_even (i : Nat) : motionI (2 * i) = .opens (tkI i) := by
  have h1 : 2 * i / 2 = i := by omega
  have h2 : 2 * i % 2 = 0 := by omega
  simp only [motionI, h1, h2, ite_true]

theorem motionI_odd (i : Nat) : motionI (2 * i + 1) = .lands (tkI i) := by
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  simp [motionI, h1, h2]

theorem blocksI {k : Nat} (hk : k < 2 * nI) : histI.blocks[k]? = some (blockI k) := by
  simp only [histI, List.getElem?_map, List.getElem?_range hk, Option.map_some]

theorem blocksI_some {k : Nat} {b : Block} (hb : histI.blocks[k]? = some b) :
    k < 2 * nI ∧ b = blockI k := by
  by_cases hk : k < 2 * nI
  · rw [blocksI hk] at hb; cases hb; exact ⟨hk, rfl⟩
  · have : histI.blocks[k]? = none :=
      List.getElem?_eq_none (by simp only [histI, List.length_map, List.length_range]; omega)
    rw [this] at hb; cases hb

theorem cutsI {k : Nat} (hk : k ≤ 2 * nI) : histI.cuts[k]? = some (cutI k) := by
  rcases k with _ | k
  · rfl
  · rw [History.cuts_getElem_succ, blocksI (by omega)]; rfl

theorem cutsI_some {k : Nat} {x : Snapshot} (hx : histI.cuts[k]? = some x) :
    k ≤ 2 * nI ∧ x = cutI k := by
  rcases k with _ | k
  · cases hx; exact ⟨Nat.zero_le _, rfl⟩
  · rw [History.cuts_getElem_succ] at hx
    cases hb : histI.blocks[k]? with
    | none => rw [hb] at hx; cases hx
    | some b =>
      rw [hb] at hx; cases hx
      obtain ⟨hk, rfl⟩ := blocksI_some hb
      exact ⟨by omega, rfl⟩

/-- Each cut or block index is an incarnation's opening or landing. -/
theorem parity (k : Nat) : ∃ i, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩

theorem cellsI_some {i a : Nat} {v : Cell} (h : cellsI i a = some v) :
    a = 0x40 ∧ v = ⟨rcI i, i * Layout.rcIncMax⟩ := by
  unfold cellsI at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-! ### The numbers -/

theorem frozen_rcI {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ nI) : Frozen (rcI i) := by
  simp only [nI, headroomIncs] at h2
  constructor <;> simp only [rcI, S, Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] <;>
    omega

theorem not_frozen_rcI0 : ¬ Frozen (rcI 0) := fun h => by
  have := h.2
  simp only [rcI, S, Layout.rcSticky, Layout.intMin, Layout.rcIncMax] at this
  omega

theorem frozen_rcI_iff {i : Nat} (h2 : i ≤ nI) : Frozen (rcI i) ↔ 1 ≤ i := by
  refine ⟨fun hf => Classical.byContradiction fun h => ?_, fun h => frozen_rcI h h2⟩
  obtain rfl : i = 0 := by omega
  exact not_frozen_rcI0 hf

theorem shared_rcI {i : Nat} (h2 : i ≤ nI) : Shared (rcI i) := by
  simp only [nI, headroomIncs] at h2
  constructor <;> simp only [rcI, S, Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] <;>
    omega

theorem rr_rcI {i : Nat} (h2 : i ≤ nI) : RcRange (rcI i) := by
  simp only [nI, headroomIncs] at h2
  constructor <;> simp only [rcI, S, Layout.rcSticky, Layout.intMin, Layout.intMax, Layout.rcIncMax] <;>
    omega

theorem rcI_succ {i : Nat} (h2 : i < nI) :
    rcI (i + 1) = wrap32 (rcI i - ((Layout.rcIncMax : Nat) : Int)) := by
  simp only [nI, headroomIncs] at h2
  rw [wrap32_eq] <;>
    simp only [rcI, S, Layout.rcSticky, Layout.intMin, Layout.intMax, Layout.rcIncMax] <;> omega

theorem tkI_wf (i : Nat) : (tkI i).WF := ⟨show 0 < Layout.rcIncMax by decide, Nat.le_refl _, rfl⟩

/-! ### The count replay -/

theorem histI_wf : ∀ x ∈ histI.cuts, x.WF := by
  intro x hx
  obtain ⟨k, hk⟩ := History.mem_cuts hx
  obtain ⟨hle, rfl⟩ := cutsI_some hk
  obtain ⟨i, rfl | rfl⟩ := parity k
  · rw [cutI_even]
    refine ⟨fun a v hv => ?_, List.nodup_nil, fun t ht => absurd ht List.not_mem_nil⟩
    obtain ⟨rfl, rfl⟩ := cellsI_some hv
    exact rr_rcI (by omega)
  · rw [cutI_odd]
    refine ⟨fun a v hv => ?_, List.pairwise_singleton _ _, fun t ht => ?_⟩
    · obtain ⟨rfl, rfl⟩ := cellsI_some hv
      exact rr_rcI (by omega)
    · rw [List.mem_singleton.mp ht]
      exact ⟨tkI_wf i, _, rfl, shared_rcI (by omega)⟩

theorem replayI_open {i : Nat} (hi : i < nI) :
    (Move.opens (tkI i)).replay ⟨cellsI i, []⟩ ⟨cellsI i, [tkI i]⟩ := by
  refine ⟨rfl, fun a v hv => ?_⟩
  obtain ⟨rfl, rfl⟩ := cellsI_some hv
  show (_ ∧ _)
  simp only [Move.amountAt, ite_true]
  refine ⟨⟨fun _ => .inr ⟨shared_rcI (by omega), Int.le_refl _⟩, fun _ h => absurd (shared_rcI (by omega)) h⟩,
    ?_⟩
  by_cases hf : Frozen (rcI i)
  · simp only [hf, ite_true, Nat.add_zero]
  · simp only [hf, ite_false]
    obtain rfl : i = 0 := by
      have := mt (frozen_rcI_iff (Nat.le_of_lt hi)).mpr hf; omega
    rfl

theorem replayI_land {i : Nat} (hi : i < nI) :
    (Move.lands (tkI i)).replay ⟨cellsI i, [tkI i]⟩ ⟨cellsI (i + 1), []⟩ := by
  refine ⟨⟨List.mem_singleton_self _, by simp, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  obtain ⟨rfl, rfl⟩ := cellsI_some hv
  show (_ ∧ _)
  have hn : (Move.lands (tkI i)).amountAt 0x40 = 0x10000 := rfl
  simp only [hn]
  refine ⟨⟨shared_rcI (by omega), rcI_succ hi⟩, ?_⟩
  rw [ite_eq_left (frozen_rcI (by omega) (by omega))]
  by_cases hf : Frozen (rcI i)
  · rw [ite_eq_left hf]
    simp only [Layout.rcIncMax]; omega
  · rw [ite_eq_right hf]
    obtain rfl : i = 0 := by
      have := mt (frozen_rcI_iff (Nat.le_of_lt hi)).mpr hf; omega
    rfl

theorem histI_count : CountReplay histI := by
  refine ⟨histI_wf, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · obtain ⟨rfl, rfl⟩ := cellsI_some hv
    exact ⟨fun h => absurd h not_frozen_rcI0, fun _ => Nat.zero_mul _⟩
  · obtain ⟨hk, rfl⟩ := blocksI_some hb
    obtain ⟨-, rfl⟩ := cutsI_some hx
    obtain ⟨i, rfl | rfl⟩ := parity k
    · show (motionI (2 * i)).replay (cutI (2 * i)) (cutI (2 * i + 1))
      rw [motionI_even, cutI_even, cutI_odd]
      exact replayI_open (by omega)
    · show (motionI (2 * i + 1)).replay (cutI (2 * i + 1)) (cutI (2 * i + 1 + 1))
      rw [motionI_odd, cutI_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, cutI_even]
      exact replayI_land (by omega)

/-- **Every landing in band**: each leaves the count above
`LEAN_RC_STUCK_ST`. -/
theorem histI_inBand : LandingInBand histI := by
  intro k x b t v hx hb hm hv
  obtain ⟨hk, rfl⟩ := blocksI_some hb
  obtain ⟨-, rfl⟩ := cutsI_some hx
  obtain ⟨i, rfl | rfl⟩ := parity k
  · change motionI (2 * i) = _ at hm
    rw [motionI_even] at hm; cases hm
  · change motionI (2 * i + 1) = _ at hm
    rw [motionI_odd] at hm; cases hm
    rw [cutI_odd] at hv
    obtain ⟨-, rfl⟩ := cellsI_some (a := 0x40) hv
    have : i < headroomIncs + 1 := by simp only [nI] at hk; omega
    simp only [tkI, rcI, S, Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax,
      headroomIncs] at this ⊢
    omega

/-- **The spend invariant at every cut.** -/
theorem histI_spendInv : ∀ x ∈ histI.cuts, SpendInv x := by
  intro x hx a v hv _
  obtain ⟨k, hk⟩ := History.mem_cuts hx
  obtain ⟨-, rfl⟩ := cutsI_some hk
  obtain ⟨-, rfl⟩ := cellsI_some hv
  simp only [rcI, S, Layout.rcIncMax]
  omega

/-- **The final count**: `LEAN_RC_STUCK_ST + 1`, in band. -/
theorem histI_final : histI.cuts[2 * nI]? = some ⟨cellsI nI, []⟩ ∧
    cellsI nI 0x40 = some ⟨Layout.rcStuckSt + 1, nI * Layout.rcIncMax⟩ := by
  refine ⟨by rw [cutsI (Nat.le_refl _), cutI_even], ?_⟩
  show some (Cell.mk (rcI nI) _) = _
  congr 2

/-- **The budget fails before the last landing**: the spend of 4094
maximal increments and the last incarnation's open maximal increment. -/
theorem histI_not_budget : ¬ EpisodeBudget literalWeight histI := by
  intro hb
  have hx := cutsI (k := 2 * headroomIncs + 1) (by simp only [nI]; omega)
  rw [cutI_odd] at hx
  have := hb _ (List.mem_of_getElem? hx) 0x40 _ rfl
  have hs : (([tkI headroomIncs].filter fun t => t.target == 0x40).map literalWeight).sum =
      Layout.rcIncMax := rfl
  rw [hs] at this
  simp only [headroomIncs, Layout.rcIncMax] at this
  omega

/-! ### The witness -/

def oI : Lifetime := ⟨0x40, 0⟩

/-- Incarnation `i` of thread 1. -/
def actorI (i : Nat) : ActorId := ⟨1, i⟩

/-- The box's modifications: the count after `j` landings, the `j`th
landing incarnation `j - 1`'s RMW. -/
def modI (j : Nat) : Modification :=
  ⟨rcI j, if j = 0 then none else some (actorI (j - 1), 1)⟩

/-- Incarnation `i`'s checked add: its test read the first modification,
its landing the modification `i + 1`. -/
def checkI (i : Nat) : CheckedAdd := ⟨actorI i, oI, Layout.rcIncMax, 0, 0, some (1, i + 1)⟩

def wI : C11Witness :=
  ⟨fun o => if o = oI then (List.range (nI + 1)).map modI else [], (List.range nI).map checkI⟩

theorem moI_get {j : Nat} (hj : j ≤ nI) : (wI.mo oI)[j]? = some (modI j) := by
  simp only [wI, ite_true, List.getElem?_map, List.getElem?_range (show j < nI + 1 by omega),
    Option.map_some]

theorem checksI_get {i : Nat} (hi : i < nI) : wI.checks[i]? = some (checkI i) := by
  simp only [wI, List.getElem?_map, List.getElem?_range hi, Option.map_some]

theorem wI_coherent : Coherent wI := by
  intro c hc
  have hc' : c ∈ (List.range nI).map checkI := by simpa only [wI] using hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
  have hi : i < nI := List.mem_range.mp hi
  have hsrc : (wI.mo oI)[0]? = some (modI 0) := moI_get (Nat.zero_le _)
  have hun : isUnstuckMt (modI 0).rc = true := by
    simp only [modI, rcI, isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq, S, Layout.rcSticky,
      Layout.intMin, Layout.rcIncMax]
    omega
  refine ⟨show 0 < Layout.rcIncMax by decide, Nat.le_refl _, ⟨modI 0, hsrc, hun⟩,
    fun _ _ _ _ _ hp => absurd hp (Nat.not_lt_zero _), fun p k hl => ?_⟩
  cases hl
  refine ⟨show 0 < 1 by decide, show 0 < i + 1 by omega, modI i, modI (i + 1), ?_, moI_get (by omega), ?_, rcI_succ hi⟩
  · rw [Nat.add_sub_cancel]; exact moI_get (by omega)
  · simp [modI, checkI]

theorem filter_actor_le {a : ActorId} {f : CheckedAdd → Bool} (hf : ∀ c, f c = true → c.actor = a) :
    ∀ {l : List CheckedAdd}, (l.map CheckedAdd.actor).Nodup → (l.filter f).length ≤ 1
  | [], _ => Nat.zero_le _
  | c :: l, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.filter_cons]
    split
    · next hc =>
      have h0 : l.filter f = [] := List.filter_eq_nil_iff.mpr fun d hd hfd => by
        have e : d.actor = c.actor := (hf d hfd).trans (hf c hc).symm
        exact hn.1 (List.mem_map.mpr ⟨d, hd, e⟩)
      rw [List.length_cons, h0]; exact Nat.le_refl _
    · exact filter_actor_le hf hn.2

open Classical in
theorem wI_one : oneOpenCheck wI := by
  intro a p
  refine filter_actor_le (a := a) (fun c h => (of_decide_eq_true h).1) ?_
  simp only [wI, List.map_map]
  exact List.Pairwise.map _ (fun i j hij e => hij (by cases e; rfl)) List.nodup_range

/-! ### The match -/

def mI : TicketWitnessMatch C histI wI where
  birth _ _ := 0
  modAt k _ := k / 2
  cut k x a v hx hv := by
    obtain ⟨hk, rfl⟩ := cutsI_some hx
    obtain ⟨rfl, rfl⟩ := cellsI_some hv
    exact ⟨modI (k / 2), moI_get (by omega), rfl⟩
  sameLife _ _ _ _ _ _ _ _ _ _ := rfl
  modMono k _ _ _ _ _ _ _ _ _ := by omega
  frozenWrites k _ _ _ _ _ _ _ _ _ _ _ := by omega
  incarnation := 0
  index _ t := t.id
  openRecord k x t hx ht := by
    obtain ⟨hk, rfl⟩ := cutsI_some hx
    obtain ⟨i, rfl | rfl⟩ := parity k
    · rw [cutI_even] at ht; exact absurd ht List.not_mem_nil
    · rw [cutI_odd, List.mem_singleton] at ht
      subst ht
      refine ⟨checkI i, checksI_get (i := i) (by omega), rfl, rfl, rfl, fun p j hl => ?_⟩
      cases hl
      show (2 * i + 1) / 2 < i + 1
      omega
  keep _ _ _ _ _ _ _ _ := rfl
  openActors k x t u _ _ hx ht hu htu := by
    obtain ⟨hk, rfl⟩ := cutsI_some hx
    obtain ⟨i, rfl | rfl⟩ := parity k
    · rw [cutI_even] at ht; exact absurd ht List.not_mem_nil
    · rw [cutI_odd, List.mem_singleton] at ht hu
      exact absurd (ht.trans hu.symm) htu
  opening j b t hb hm := by
    obtain ⟨hj, rfl⟩ := blocksI_some hb
    obtain ⟨i, rfl | rfl⟩ := parity j
    · change motionI (2 * i) = _ at hm
      rw [motionI_even] at hm; cases hm
      exact ⟨checkI i, checksI_get (i := i) (by omega), rfl, fun r h => by cases h⟩
    · change motionI (2 * i + 1) = _ at hm
      rw [motionI_odd] at hm; cases hm
  landing l b t hb hm := by
    obtain ⟨hl, rfl⟩ := blocksI_some hb
    obtain ⟨i, rfl | rfl⟩ := parity l
    · change motionI (2 * i) = _ at hm
      rw [motionI_even] at hm; cases hm
    · change motionI (2 * i + 1) = _ at hm
      rw [motionI_odd] at hm; cases hm
      refine ⟨checkI i, 1, checksI_get (i := i) (by omega), rfl, ?_, ?_, fun h => by cases h⟩
      · show some (1, i + 1) = some (1, (2 * i + 1 + 1) / 2)
        rw [show (2 * i + 1 + 1) / 2 = i + 1 by omega]
      · show (2 * i + 1) / 2 + 1 = (2 * i + 1 + 1) / 2
        omega

theorem mI_entryFits (p : WorkloadCredits) : mI.EntryFits p := by
  intro a v hv hf
  obtain ⟨rfl, rfl⟩ := cellsI_some hv
  exact absurd hf not_frozen_rcI0

/-- **No credits size the incarnations' workload**: `Sized` would give the
budget (`episodeBudget_of_sized`), which fails. -/
theorem histI_not_sized (p : WorkloadCredits) : ¬ mI.Sized p := fun hs =>
  histI_not_budget (episodeBudget_of_sized histI_count mI wI_coherent wI_one p (mI_entryFits p) hs)

end LeanObjectModelTests.SizedHeadroom
