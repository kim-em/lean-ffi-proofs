/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel.SelectedPrefix
import LeanObjectModelTests.SelectedExecution

/-!
# Tests: a selected run's count replay, derived prefix by prefix (SELECTED-EXECUTION)

- **The hypotheses are jointly satisfiable** (`race_derived`,
  `race_replay_derived`): the race (`raceRun`) is `Faithful`
  (`race_faithful`), sized (`race_sized`) and fits its entry
  (`race_entryFits`); with its entry and local replays (here from its
  count replay, `entryOK_of_countReplay`, `localReplay_of_countReplay`)
  the per-prefix induction gives its count replay and band, and its
  image's facts its replay.
- **A prefix is a valid run** (`race_prefix_eventsOK`). For the race, the
  re-siting is needed: the race truncated to two blocks with its sites
  kept fails `Current` (`race_truncated_not_current`), since the box is
  live at the entry and thread 1's landing is still sited in block 2.
  (`Current` checks the sites of a lifetime live at a retained cut only.)
-/

namespace LeanObjectModelTests.SelectedPrefix

open LeanObjectModel LeanObjectModel.EpisodeReplay LeanObjectModelTests
open LeanObjectModel.ActorWitness
open LeanObjectModelTests.EpisodeReplay
open LeanObjectModelTests.ReplayReads
open LeanObjectModelTests.SelectedExecution
open LeanObjectModelTests.StaleInc (S)
open LeanObjectModelTests.TempRunS (r m₀ Rm)
open LeanObjectModelTests.SizedHeadroom (noCredit)

/-! ## The race, faithful -/

theorem race_blocks {j : Nat} {b : Block} (hb : raceRun.history.blocks[j]? = some b) :
    (j = 0 ∧ b = ⟨.opens t1, none, x1⟩) ∨ (j = 1 ∧ b = ⟨.opens t0, some (.check (S + 1)), x2⟩) ∨
      (j = 2 ∧ b = ⟨.lands t1, none, x3⟩) ∨ (j = 3 ∧ b = ⟨.lands t0, some .land, x4⟩) := by
  rcases j with _ | _ | _ | _ | j
  · cases hb; exact .inl ⟨rfl, rfl⟩
  · cases hb; exact .inr (.inl ⟨rfl, rfl⟩)
  · cases hb; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · cases hb; exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  · simp [raceRun, wRun, hist] at hb

theorem race_check {k : Nat} {t : Ticket} {c : CheckedAdd} (h : raceRun.CheckAt k t c) :
    (t.id = 0 ∧ c = cCall) ∨ (t.id ≠ 0 ∧ c = cT1) := by
  unfold SelectedRun.CheckAt at h
  simp only [raceRun, wRun] at h
  by_cases e : t.id = 0
  · rw [ite_eq_left e] at h; cases h; exact .inl ⟨e, rfl⟩
  · rw [ite_eq_right e] at h; cases h; exact .inr ⟨e, rfl⟩

theorem race_event {j : Nat} {α : ActorId} {p : Nat} (h : raceRun.EventAt j α p) :
    (j = 0 ∧ α = thread1 ∧ p = 0) ∨ (j = 1 ∧ α = call ∧ p = 0) ∨
      (j = 2 ∧ α = thread1 ∧ p = 1) ∨ (j = 3 ∧ α = call ∧ p = 1) := by
  obtain ⟨b, hb, ⟨t, c, hm, hc, ha, hp⟩ | ⟨t, c, i, hm, hc, ha, hl⟩⟩ := h
  all_goals
    rcases race_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm <;>
      rcases race_check hc with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> (try exact absurd e (by decide)) <;>
      (try cases hl) <;> subst ha <;> (try subst hp) <;> decide

theorem race_faithful : raceRun.Faithful C where
  programOrder j j' α p p' h h' hlt := by
    rcases race_event h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases race_event h' with ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ <;>
      first | omega | exact absurd e (by decide)
  openRuns k t c b ht hc hb ha := by
    obtain ⟨x, hx, htx⟩ := ht
    rcases race_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hx; cases htx
    · cases hx
      simp only [x1, List.mem_singleton] at htx; subst htx
      rcases race_check hc with ⟨e, -⟩ | ⟨-, rfl⟩
      · cases e
      · exact absurd ha (by decide)
    · cases hx
      simp only [x2, List.mem_cons, List.not_mem_nil, or_false] at htx
      rcases htx with rfl | rfl <;> rcases race_check hc with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
        first | exact absurd e (by decide) | exact absurd ha (by decide) | rfl
    · cases hx
      simp only [x3, List.mem_singleton] at htx; subst htx
      rcases race_check hc with ⟨-, rfl⟩ | ⟨e, -⟩
      · rfl
      · exact absurd rfl e
  envOffTid j b hb hn := by
    rcases race_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | (cases hn; done) | simp [raceRun, wRun, actRace, C, thread1]
  writerLands o i m α p j hm hw hs := by
    by_cases ho : o = o40
    · subst ho
      simp only [raceRun, wRun, ↓reduceIte] at hs
      rcases i with _ | _ | _ | i
      · cases hm; cases hw
      · cases hm; cases hw; cases hs; exact ⟨_, t1, cT1, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hm; cases hw; cases hs; exact ⟨_, t0, cCall, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hm
    · simp only [raceRun, wRun] at hs; rw [ite_eq_right ho] at hs; cases hs
  rcRange o i m hm := by
    simp only [raceRun, wRun, wRace] at hm
    split at hm
    · rcases i with _ | _ | _ | i
      · cases hm; exact rr_S1
      · cases hm; exact rr_S
      · cases hm; exact rr_S1'
      · cases hm
    · split at hm
      · rcases i with _ | i
        · cases hm; unfold RcRange; decide
        · cases hm
      · cases hm
  blockSites o i j hi hs := by
    by_cases ho : o = o40
    · subst ho
      simp only [raceRun, wRun, ↓reduceIte] at hs
      rcases i with _ | _ | i <;> simp only [siteRace, reduceCtorEq, EventSite.block.injEq] at hs <;>
        (subst hs; decide)
    · simp only [raceRun, wRun] at hs; rw [ite_eq_right ho] at hs; cases hs
  openingSeen j b t c hb hm hc := by
    rcases race_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm <;>
      rcases race_check hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> trivial
  landsOpen j b t hb hm := by
    rcases race_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
    · exact ⟨x2, rfl, by simp [x2]⟩
    · exact ⟨x3, rfl, by simp [x3]⟩

/-! ## The race's size, over the run's fields -/

theorem race_entryFits : raceRun.EntryFits noCredit := by
  intro a v hv hf
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hf not_frozen_S1
  · exact absurd hf not_frozen_0

theorem race_sized : raceRun.Sized noCredit :=
  (SelectedRun.ticketMatch_sized hist_count race_eventsOK noCredit).mp
    ((raceRun.ticketMatch C hist_count race_eventsOK).sized_of_small noCredit (cap := 0)
      (fun _ => Nat.le_refl _) fun x hx => by
        simp only [raceRun, wRun, hist, History.cuts, List.map, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)

/-! ## The derivation -/

/-- **The race's count replay and band, derived** by the per-prefix
induction. The entry and local replays come from `hist_count`, so this
checks that the hypotheses are jointly satisfiable, not that the race's
count replay follows from phase-level evidence. -/
theorem race_derived : CountReplay hist ∧ LandingInBand hist :=
  SelectedRun.countReplay_landingInBand race_eventsOK race_faithful
    (SelectedRun.entryOK_of_countReplay hist_count) (SelectedRun.localReplay_of_countReplay hist_count)
    noCredit race_entryFits race_sized

/-- **The race's replay, reassembled**: a round-trip check, not an
independent derivation. The image's facts are taken from the proved
`race_replay`, and the entry and local replays from `hist_count`; this
checks that the premises are jointly satisfiable and that
`replay_of_image` reassembles the replay. -/
theorem race_replay_derived : Replay C hist [] (r Rm m₀) tr ∧ LandingInBand hist :=
  SelectedRun.replay_of_image race_eventsOK race_faithful
    (SelectedRun.entryOK_of_countReplay hist_count) (SelectedRun.localReplay_of_countReplay hist_count)
    noCredit race_entryFits race_sized fun _ => (SelectedRun.replay_iff_image.mp race_replay).2

/-! ## A prefix, re-sited -/

theorem race_prefix_eventsOK : EventsOK C (raceRun.restrict 2) :=
  SelectedRun.restrict_eventsOK race_eventsOK

/-- The race's first two blocks with its sites kept. -/
def raceTruncated : SelectedRun := { raceRun with history := ⟨x0, hist.blocks.take 2⟩ }

/-- **Truncation alone is not a valid run**: thread 1's landing, sited in
block 2, is outside the two-block history. -/
theorem race_truncated_not_current : ¬ raceTruncated.Current := by
  intro h
  have := ((h 0 0x40 ⟨S + 1, 0⟩ ⟨x0, rfl, rfl⟩).2 1 (by decide)).2 2 rfl
  simp [raceTruncated, hist] at this

end LeanObjectModelTests.SelectedPrefix
