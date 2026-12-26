/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel.SelectedExecution
import LeanObjectModelTests.SizedHeadroom
import LeanObjectModelTests.ReplayReadsCascade

/-!
# Tests: a selected execution projected to its matches (SELECTED-EXECUTION)

- **The existing fixtures projected**, each with its own witness: the race
  (`raceRun`, `race_eventsOK`, `raceProj`, through `race_replay`), its
  check and landing one record, thread 1's its own nonzero one
  (`race_projected_thread1_record`), its budget from the projected match
  (`race_budget_projected`); the check open at entry (`suffixRun`,
  `suffixProj`) and the check open at the end (`prefixRun`, `prefixProj`),
  each with `wRace`; the cascade's two-write block (`cascadeRun`,
  `cascade_projects`, with `wR`), the projected call match moving the
  box's current modification by two across it; and the thaw (`thawRun`,
  `thawMatch`, with `wT`), at the `CountReplay` layer (no `Replay` is supplied),
  its budget from the projected match (`thaw_budget_projected`).
- **The run model admits a run no matched replay has**
  (`tr₂_seq_no_matched_replay`): `tr₂` is a `GRunS.Seq` run, but no
  replay of it, whatever its history, has a `CallWitnessMatch` to a
  coherent witness with one open check per actor (`tr₂_lands`,
  `tr₂_frozen`, `Replay.callLandings_frozen_stretch`); so no valid
  selected run replays it (`tr₂_no_selected_run`).
- **Each validity condition does work** (`OnlyFails`, `each_condition_needed`):
  for each of `EventsOK`'s twelve conditions, a small selected run that
  fails it and satisfies the other eleven. They are hand-built histories,
  not replays of runs: `EventsOK` does not mention the replay. The
  `ownActor` run attributes an ordinary own block to another thread: on a
  replay, the call's check and landing blocks also get the call's actor
  from `openTicket` and `CallImage` (a call check opens, and a call
  landing lands, a ticket of the call's), so `ownActor` is needed there
  only at the `CountReplay` layer (`SelectedRun.ticketMatch`).
- **A new object's initialization before its adoption** (`initFresh_eventsOK`):
  its count written raw in a block before the cut preceding the adopting
  block is admitted by `freshLife`, and a later modification seen there is
  rejected, `freshLife` alone failing (`badFreshSeen_only`).
-/

namespace LeanObjectModelTests.SelectedExecution

open LeanObjectModel LeanObjectModel.EpisodeReplay LeanObjectModelTests
open LeanObjectModel.ActorWitness
open LeanObjectModelTests.EpisodeReplay
open LeanObjectModelTests.ReplayReads
open LeanObjectModelTests.StaleInc (S)
open LeanObjectModelTests.TempRunS (r m₀ Rm R1)
open LeanObjectModelTests.SizedHeadroom (noCredit)

/-! ## The race's slices: one shape -/

/-- The race's witness (`wRace`) as a selected run of a history of the
race's cuts: the box's modifications at the sites `s40`, the constructor's
before the entry; the box's current modification `modOf`; the call's
ticket (`t0`) to `cCall`, thread 1's (`t1`) to `cT1`; each block's actor
`act`. -/
def wRun (h : History) (s40 : Nat → EventSite) (modOf : Nat → Nat) (act : Nat → ActorId) :
    SelectedRun where
  history := h
  witness := wRace
  site o i := if o = o40 then s40 i else .before
  incarnation := 0
  actorAt := act
  positionAt _ _ := 0
  birth _ _ := 0
  modAt k a := if a = 0x40 then modOf k else 0
  index _ t := if t.id = 0 then 0 else 1

section
variable {h : History} {s40 : Nat → EventSite} {modOf : Nat → Nat} {act : Nat → ActorId}

theorem wRun_cells (hcut : ∀ (k : Nat) (x : Snapshot), h.cuts[k]? = some x → ∃ rc sp l, x = ⟨cells rc sp, l⟩)
    {k a : Nat} {v : Cell} (hv : (wRun h s40 modOf act).LiveAt k a v) :
    ∃ rc sp, (a = 0x40 ∧ v = ⟨rc, sp⟩) ∨ (a = 0x100 ∧ v = ⟨0, 0⟩) := by
  obtain ⟨x, hx, hv⟩ := hv
  obtain ⟨rc, sp, l, rfl⟩ := hcut k x hx
  exact ⟨rc, sp, cells_some hv⟩

theorem wRun_current (hlen : ∀ i j, s40 i = .block j → j < h.blocks.length)
    (hcut : ∀ (k : Nat) (x : Snapshot), h.cuts[k]? = some x → ∃ rc sp l, x = ⟨cells rc sp, l⟩ ∧
      (∃ m, mo40[modOf k]? = some m ∧ m.rc = rc) ∧
      ∀ i, i < 3 → ((s40 i).seen k ↔ i ≤ modOf k)) :
    (wRun h s40 modOf act).Current := by
  intro k a v ⟨x, hx, hv⟩
  obtain ⟨rc, sp, l, rfl, ⟨m, hm, hmr⟩, hseen⟩ := hcut k x hx
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨m, hm, hmr⟩, fun i hi => ⟨hseen i hi, hlen i⟩⟩
  · refine ⟨⟨⟨0, none⟩, rfl, rfl⟩, fun i hi => ?_⟩
    have hi' : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact ⟨⟨fun _ => Nat.le_refl _, fun _ => trivial⟩, fun j e => by cases e⟩

theorem wRun_sameLife : (wRun h s40 modOf act).SameLife := fun _ _ _ _ _ _ => rfl

theorem wRun_freshLife (hcut : ∀ (k : Nat) (x : Snapshot), h.cuts[k]? = some x → ∃ rc sp l, x = ⟨cells rc sp, l⟩) :
    (wRun h s40 modOf act).FreshLife := by
  intro k a v hv ⟨x, hx, hn⟩
  obtain ⟨rc, sp, l, rfl⟩ := hcut k x hx
  obtain ⟨rc', sp', h'⟩ := wRun_cells hcut hv
  rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hn

/-- With the box's block sites distinct, every block has at most one
modification of every lifetime. -/
theorem wRun_oneWrite (hs : ∀ i i' j, i < 3 → i' < 3 → s40 i = .block j → s40 i' = .block j → i = i')
    (o : Lifetime) (j : Nat) : (wRun h s40 modOf act).OneWriteIn o j := by
  intro i i' hi hi' e e'
  by_cases ho : o = o40
  · subst ho
    exact hs i i' j hi hi' e e'
  · simp only [wRun, ho, ite_false] at e
    cases e

theorem wRun_frozenBlock (hs : ∀ i i' j, i < 3 → i' < 3 → s40 i = .block j → s40 i' = .block j → i = i') :
    (wRun h s40 modOf act).FrozenBlock := fun _ _ _ _ _ _ _ _ => wRun_oneWrite hs _ _

theorem wRun_openTicket (hs0 : s40 0 = .before)
    (hopen : ∀ k t, (wRun h s40 modOf act).OpenAt k t →
      (t = t0 ∧ ¬ (s40 2).seen k) ∨ (t = t1 ∧ ¬ (s40 1).seen k)) :
    (wRun h s40 modOf act).OpenTicket C := by
  intro k t ht
  rcases hopen k t ht with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · refine ⟨cCall, rfl, rfl, rfl, rfl, fun _ => rfl, by simp [wRun, cCall, hs0, EventSite.seen],
      Nat.le_refl _, fun p i hl => ?_⟩
    cases hl
    exact ⟨Nat.zero_le _, hn⟩
  · refine ⟨cT1, rfl, rfl, rfl, rfl, fun hc => by simp [Ticket.ofCall, t1, C] at hc,
      by simp [wRun, cT1, hs0, EventSite.seen], Nat.le_refl _,
      fun p i hl => ?_⟩
    cases hl
    exact ⟨Nat.zero_le _, hn⟩

theorem wRun_openInjective
    (hopen : ∀ k t, (wRun h s40 modOf act).OpenAt k t → t = t0 ∨ t = t1) :
    (wRun h s40 modOf act).OpenInjective := by
  intro k t u ht hu e
  rcases hopen k t ht with rfl | rfl <;> rcases hopen k u hu with rfl | rfl
  · rfl
  · cases e
  · cases e
  · rfl

theorem wRun_keep : (wRun h s40 modOf act).Keep := fun _ _ _ _ => rfl

/-- With the box's checked adds' RMWs at their actors' blocks, every
recorded RMW in a block is its actor's. -/
theorem wRun_rmw
    (hw : ∀ i m α p j, mo40[i]? = some m → m.writer = some (α, p) → s40 i = .block j → α = act j)
    (j : Nat) : ∀ o i m α p, ((wRun h s40 modOf act).witness.mo o)[i]? = some m →
      m.writer = some (α, p) → (wRun h s40 modOf act).site o i = .block j →
      α = (wRun h s40 modOf act).actorAt j := by
  intro o i m α p hm hwr hs
  by_cases ho : o = o40
  · subst ho
    exact hw i m α p j hm hwr (by simpa [wRun] using hs)
  · simp only [wRun, ho, ite_false] at hs
    cases hs

end

/-! ## The race -/

/-- The box's sites in the race: the entry's count before it, thread 1's
landing in block 2, the call's in block 3. -/
def siteRace : Nat → EventSite
  | 0 => .before
  | 1 => .block 2
  | _ => .block 3

/-- The race's blocks' actors: the call's at its check (1) and landing (3). -/
def actRace (j : Nat) : ActorId := if j = 1 ∨ j = 3 then call else thread1

def raceRun : SelectedRun := wRun hist siteRace modRace actRace

theorem siteRace_inj : ∀ i i' j, i < 3 → i' < 3 → siteRace i = .block j → siteRace i' = .block j →
    i = i' := by
  intro i i' j hi hi' e e'
  rcases i with _ | _ | _ | i <;> rcases i' with _ | _ | _ | i' <;>
    first | omega | (simp only [siteRace, EventSite.block.injEq, reduceCtorEq] at e e' <;> omega)

theorem race_cells : ∀ (k : Nat) (x : Snapshot), hist.cuts[k]? = some x → ∃ rc sp l, x = ⟨cells rc sp, l⟩ := by
  intro k x hx
  obtain ⟨rc, sp, l, e, -⟩ := cuts_hist k x hx
  exact ⟨rc, sp, l, e⟩

theorem race_open : ∀ k t, raceRun.OpenAt k t →
    (t = t0 ∧ ¬ (siteRace 2).seen k) ∨ (t = t1 ∧ ¬ (siteRace 1).seen k) := by
  intro k t ⟨x, hx, ht⟩
  rcases k with _ | _ | _ | _ | _ | k
  · cases hx; exact absurd ht List.not_mem_nil
  · cases hx
    simp only [x1, List.mem_singleton] at ht
    exact .inr ⟨ht, by simp [siteRace, EventSite.seen]⟩
  · cases hx
    simp only [x2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .inl ⟨rfl, by simp [siteRace, EventSite.seen]⟩
    · exact .inr ⟨rfl, by simp [siteRace, EventSite.seen]⟩
  · cases hx
    simp only [x3, List.mem_singleton] at ht
    exact .inl ⟨ht, by simp [siteRace, EventSite.seen]⟩
  · cases hx; simp [x4] at ht
  · simp [raceRun, wRun, hist, History.cuts] at hx

theorem race_rmw : ∀ i m α p j, mo40[i]? = some m → m.writer = some (α, p) →
    siteRace i = .block j → α = actRace j := by
  intro i m α p j hm hw hs
  rcases i with _ | _ | _ | i
  · cases hm; cases hw
  · cases hm; cases hw; cases hs; decide
  · cases hm; cases hw; cases hs; decide
  · cases hm

theorem race_eventsOK : EventsOK C raceRun where
  coherent := wRace_coherent
  oneOpen := wRace_one
  current := wRun_current (fun i j e => by
      rcases i with _ | _ | i <;> simp only [siteRace, reduceCtorEq, EventSite.block.injEq] at e <;>
        (subst e; decide)) fun k x hx => by
    obtain ⟨rc, sp, l, e, hm⟩ := cuts_hist k x hx
    refine ⟨rc, sp, l, e, hm, fun i hi => ?_⟩
    have hk : k ≤ 4 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp [hist, History.cuts] at this; omega
    rcases k with _ | _ | _ | _ | _ | k <;> (try omega) <;>
      rcases i with _ | _ | _ | i <;> first | omega | simp [siteRace, EventSite.seen, modRace]
  sameLife := wRun_sameLife
  freshLife := wRun_freshLife race_cells
  frozenBlock := wRun_frozenBlock siteRace_inj
  openTicket := wRun_openTicket rfl race_open
  openInjective := wRun_openInjective fun k t ht => (race_open k t ht).imp (·.1) (·.1)
  keep := wRun_keep
  ownActor j b hb := by
    refine ⟨?_, wRun_rmw race_rmw j⟩
    rcases j with _ | _ | _ | _ | j
    · cases hb; decide
    · cases hb; decide
    · cases hb; decide
    · cases hb; decide
    · simp [raceRun, wRun, hist] at hb
  opening j b t hb hm := by
    rcases j with _ | _ | _ | _ | j
    · cases hb; cases hm
      exact ⟨cT1, rfl, rfl, rfl, fun obs h => by cases h⟩
    · cases hb; cases hm
      exact ⟨cCall, rfl, rfl, rfl, fun obs h => by cases h; exact ⟨_, rfl, rfl⟩⟩
    · cases hb; cases hm
    · cases hb; cases hm
    · simp [raceRun, wRun, hist] at hb
  landing j b t hb hm := by
    rcases j with _ | _ | _ | _ | j
    · cases hb; cases hm
    · cases hb; cases hm
    · cases hb; cases hm
      exact ⟨cT1, 1, 1, rfl, rfl, rfl, rfl, rfl, wRun_oneWrite siteRace_inj _ _⟩
    · cases hb; cases hm
      exact ⟨cCall, 1, 2, rfl, rfl, rfl, rfl, rfl, wRun_oneWrite siteRace_inj _ _⟩
    · simp [raceRun, wRun, hist] at hb

/-- **The race projected**: its replay (`race_replay`), the witness laws,
both matches. -/
def raceProj : Projection C raceRun [] (r Rm m₀) tr := raceRun.project C race_replay race_eventsOK

/-- The projected call match pairs the call's check (block 1) and landing
(block 3) with one record, `cCall`. -/
theorem race_projected_record :
    raceProj.call.record 1 = 0 ∧ raceProj.call.record 3 = 0 ∧ wRace.checks[0]? = some cCall :=
  ⟨rfl, rfl, rfl⟩

/-- The projected ticket match gives thread 1's opening (block 0) and
landing (block 2) its record, `cT1` (index 1, not `recordOf`'s default
`0`). The run's `index` does not depend on the cut, so this checks that
the lookup returns the ticket's record, not which side of the block it
reads; that is `recordOf`'s definition (`recordOf_opens`,
`recordOf_lands`). -/
theorem race_projected_thread1_record :
    raceProj.tickets.recordOf 0 = 1 ∧ raceProj.tickets.recordOf 2 = 1 ∧ wRace.checks[1]? = some cT1 :=
  ⟨rfl, rfl, rfl⟩

/-- **The race's budget from the projected match.** -/
theorem race_budget_projected : EpisodeBudget literalWeight hist :=
  episodeBudget_of_sized hist_count raceProj.tickets wRace_coherent wRace_one noCredit
    (by
      intro a v hv hf
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hf not_frozen_S1
      · exact absurd hf not_frozen_0)
    (raceProj.tickets.sized_of_small noCredit (cap := 0) (fun _ => Nat.le_refl _) fun x hx => by
      simp only [raceRun, wRun, hist, History.cuts, List.map, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)

/-! ## A check open at entry: the race's suffix -/

/-- The box's sites in the suffix: the entry's count before it, thread 1's
landing in block 0, the call's in block 1. -/
def siteS : Nat → EventSite
  | 0 => .before
  | 1 => .block 0
  | _ => .block 1

def actS (j : Nat) : ActorId := if j = 1 then call else thread1

def suffixRun : SelectedRun := wRun histS siteS modS actS

theorem siteS_inj : ∀ i i' j, i < 3 → i' < 3 → siteS i = .block j → siteS i' = .block j → i = i' := by
  intro i i' j hi hi' e e'
  rcases i with _ | _ | _ | i <;> rcases i' with _ | _ | _ | i' <;>
    first | omega | (simp only [siteS, EventSite.block.injEq, reduceCtorEq] at e e' <;> omega)

theorem suffix_cells : ∀ (k : Nat) (x : Snapshot), histS.cuts[k]? = some x →
    ∃ rc sp l, x = ⟨cells rc sp, l⟩ := by
  intro k x hx
  obtain ⟨rc, sp, l, e, -⟩ := cuts_histS k x hx
  exact ⟨rc, sp, l, e⟩

theorem suffix_open : ∀ k t, suffixRun.OpenAt k t →
    (t = t0 ∧ ¬ (siteS 2).seen k) ∨ (t = t1 ∧ ¬ (siteS 1).seen k) := by
  intro k t ⟨x, hx, ht⟩
  rcases k with _ | _ | _ | k
  · cases hx
    change t ∈ [t0, t1] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .inl ⟨rfl, by simp [siteS, EventSite.seen]⟩
    · exact .inr ⟨rfl, by simp [siteS, EventSite.seen]⟩
  · cases hx
    simp only [x3, List.mem_singleton] at ht
    exact .inl ⟨ht, by simp [siteS, EventSite.seen]⟩
  · cases hx; simp [x4] at ht
  · simp [suffixRun, wRun, histS, History.cuts] at hx

theorem suffix_rmw : ∀ i m α p j, mo40[i]? = some m → m.writer = some (α, p) →
    siteS i = .block j → α = actS j := by
  intro i m α p j hm hw hs
  rcases i with _ | _ | _ | i
  · cases hm; cases hw
  · cases hm; cases hw; cases hs; decide
  · cases hm; cases hw; cases hs; decide
  · cases hm

theorem suffix_eventsOK : EventsOK C suffixRun where
  coherent := wRace_coherent
  oneOpen := wRace_one
  current := wRun_current (fun i j e => by
      rcases i with _ | _ | i <;> simp only [siteS, reduceCtorEq, EventSite.block.injEq] at e <;>
        (subst e; decide)) fun k x hx => by
    obtain ⟨rc, sp, l, e, hm⟩ := cuts_histS k x hx
    refine ⟨rc, sp, l, e, hm, fun i hi => ?_⟩
    have hk : k ≤ 2 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp [histS, History.cuts] at this; omega
    rcases k with _ | _ | _ | k <;> (try omega) <;>
      rcases i with _ | _ | _ | i <;> first | omega | simp [siteS, EventSite.seen, modS]
  sameLife := wRun_sameLife
  freshLife := wRun_freshLife suffix_cells
  frozenBlock := wRun_frozenBlock siteS_inj
  openTicket := wRun_openTicket rfl suffix_open
  openInjective := wRun_openInjective fun k t ht => (suffix_open k t ht).imp (·.1) (·.1)
  keep := wRun_keep
  ownActor j b hb := by
    refine ⟨?_, wRun_rmw suffix_rmw j⟩
    rcases j with _ | _ | j
    · cases hb; decide
    · cases hb; decide
    · simp [suffixRun, wRun, histS] at hb
  opening j b t hb hm := by
    rcases j with _ | _ | j
    · cases hb; cases hm
    · cases hb; cases hm
    · simp [suffixRun, wRun, histS] at hb
  landing j b t hb hm := by
    rcases j with _ | _ | j
    · cases hb; cases hm
      exact ⟨cT1, 1, 1, rfl, rfl, rfl, rfl, rfl, wRun_oneWrite siteS_inj _ _⟩
    · cases hb; cases hm
      exact ⟨cCall, 1, 2, rfl, rfl, rfl, rfl, rfl, wRun_oneWrite siteS_inj _ _⟩
    · simp [suffixRun, wRun, histS] at hb

/-- **The suffix projected**: the call's ticket open at entry, its landing's
record `cCall`. -/
def suffixProj : Projection C suffixRun [] (r R1 m₀) trS :=
  suffixRun.project C suffix_replay suffix_eventsOK

theorem suffix_projected_record : suffixProj.call.record 1 = 0 := rfl

/-! ## A check open at the end: the race's prefix -/

/-- The box's sites in the prefix: the entry's count before it, both
landings after the last cut. -/
def siteP : Nat → EventSite
  | 0 => .before
  | _ => .after

def actP (j : Nat) : ActorId := if j = 1 then call else thread1

def prefixRun : SelectedRun := wRun histP siteP (fun _ => 0) actP

theorem siteP_inj : ∀ i i' j, i < 3 → i' < 3 → siteP i = .block j → siteP i' = .block j → i = i' := by
  intro i i' j _ _ e _
  rcases i with _ | i <;> cases e

theorem prefix_cells : ∀ (k : Nat) (x : Snapshot), histP.cuts[k]? = some x →
    ∃ rc sp l, x = ⟨cells rc sp, l⟩ := by
  intro k x hx
  obtain ⟨rc, sp, l, e, -⟩ := cuts_histP k x hx
  exact ⟨rc, sp, l, e⟩

theorem prefix_open : ∀ k t, prefixRun.OpenAt k t →
    (t = t0 ∧ ¬ (siteP 2).seen k) ∨ (t = t1 ∧ ¬ (siteP 1).seen k) := by
  intro k t ⟨x, hx, ht⟩
  rcases k with _ | _ | _ | k
  · cases hx; exact absurd ht List.not_mem_nil
  · cases hx
    simp only [x1, List.mem_singleton] at ht
    exact .inr ⟨ht, id⟩
  · cases hx
    simp only [x2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .inl ⟨rfl, id⟩
    · exact .inr ⟨rfl, id⟩
  · simp [prefixRun, wRun, histP, History.cuts] at hx

theorem prefix_rmw : ∀ i m α p j, mo40[i]? = some m → m.writer = some (α, p) →
    siteP i = .block j → α = actP j := by
  intro i m α p j _ _ hs
  rcases i with _ | i <;> cases hs

theorem prefix_eventsOK : EventsOK C prefixRun where
  coherent := wRace_coherent
  oneOpen := wRace_one
  current := wRun_current (fun i j e => by
      rcases i with _ | i <;> simp only [siteP, reduceCtorEq] at e) fun k x hx => by
    obtain ⟨rc, sp, l, e, hm⟩ := cuts_histP k x hx
    refine ⟨rc, sp, l, e, hm, fun i hi => ?_⟩
    rcases i with _ | i
    · exact ⟨fun _ => Nat.le_refl _, fun _ => trivial⟩
    · exact ⟨fun h => h.elim, fun h => absurd h (by omega)⟩
  sameLife := wRun_sameLife
  freshLife := wRun_freshLife prefix_cells
  frozenBlock := wRun_frozenBlock siteP_inj
  openTicket := wRun_openTicket rfl prefix_open
  openInjective := wRun_openInjective fun k t ht => (prefix_open k t ht).imp (·.1) (·.1)
  keep := wRun_keep
  ownActor j b hb := by
    refine ⟨?_, wRun_rmw prefix_rmw j⟩
    rcases j with _ | _ | j
    · cases hb; decide
    · cases hb; decide
    · simp [prefixRun, wRun, histP] at hb
  opening j b t hb hm := by
    rcases j with _ | _ | j
    · cases hb; cases hm
      exact ⟨cT1, rfl, rfl, rfl, fun obs h => by cases h⟩
    · cases hb; cases hm
      exact ⟨cCall, rfl, rfl, rfl, fun obs h => by cases h; exact ⟨_, rfl, rfl⟩⟩
    · simp [prefixRun, wRun, histP] at hb
  landing j b t hb hm := by
    rcases j with _ | _ | j
    · cases hb; cases hm
    · cases hb; cases hm
    · simp [prefixRun, wRun, histP] at hb

/-- **The prefix projected**: the call's check open at the end, its
record `cCall`. -/
def prefixProj : Projection C prefixRun [] (r Rm m₀) trP :=
  prefixRun.project C prefix_replay prefix_eventsOK

theorem prefix_projected_record : prefixProj.call.record 1 = 0 := rfl

/-! ## A whole drop's two writes in one block: the cascade -/

section Cascade

open LeanObjectModelTests.ReplayReadsCascade.Run (wR moB oB callA modB cells0 cells0_some
  wR_coherent cascade_replay wf0 G0 trR)

/-- The box's sites in the cascade: the entry's count before it, the
cascade's two `dec`s in block 0, the call's landing in block 2. -/
def siteR : Nat → EventSite
  | 0 => .before
  | 1 => .block 0
  | 2 => .block 0
  | _ => .block 2

def cascadeRun : SelectedRun where
  history := ReplayReadsCascade.Run.histR
  witness := wR
  site o i := if o = oB then siteR i else .before
  incarnation := 0
  actorAt j := if j = 0 then thread1 else callA
  positionAt _ _ := 0
  birth _ _ := 0
  modAt k a := if a = 0x40 then modB k else 0
  index _ _ := 0

open Classical in
theorem wR_one : oneOpenCheck wR := fun _ _ => List.length_filter_le _ [ReplayReadsCascade.Run.cB]

theorem cascade_live {k a : Nat} {v : Cell} (hv : cascadeRun.LiveAt k a v) :
    (a = 0x40 ∧ k ≤ 3 ∧ ∃ m, moB[modB k]? = some m ∧ m.rc = v.rc) ∨ (a = 0x100 ∧ v = ⟨0, 0⟩) ∨
      (a = 0x200 ∧ k = 0 ∧ v = ⟨1, 0⟩) := by
  obtain ⟨x, hx, hv⟩ := hv
  rcases k with _ | _ | _ | _ | k
  · cases hx
    rcases cells0_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by omega, _, rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · cases hx
    rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by omega, _, rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
  · cases hx
    rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by omega, _, rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
  · cases hx
    rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by omega, _, rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
  · simp [cascadeRun, ReplayReadsCascade.Run.histR, History.cuts] at hx

/-- Every block other than the cascade's has at most one modification of
every lifetime. -/
theorem cascade_oneWrite (o : Lifetime) {j : Nat} (hj : j ≠ 0) : cascadeRun.OneWriteIn o j := by
  intro i i' hi hi' e e'
  by_cases ho : o = oB
  · subst ho
    have hl : (wR.mo oB).length = 4 := rfl
    simp only [cascadeRun, ite_true] at e e'
    change i < (wR.mo oB).length at hi
    change i' < (wR.mo oB).length at hi'
    rw [hl] at hi hi'
    rcases i with _ | _ | _ | _ | i <;> rcases i' with _ | _ | _ | _ | i' <;>
      first | omega | (simp only [siteR, EventSite.block.injEq, reduceCtorEq] at e e' <;> omega)
  · simp only [cascadeRun, ho, ite_false] at e
    cases e

/-- No count of the cascade is frozen. -/
theorem cascade_not_frozen {k a : Nat} {v : Cell} (hv : cascadeRun.LiveAt k a v) : ¬ Frozen v.rc := by
  rcases cascade_live hv with ⟨-, hk, m, hm, hmr⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩
  · rw [← hmr]
    rcases k with _ | _ | _ | _ | k
    · cases hm; exact ReplayReadsCascade.Run.not_frozen_lt (by decide)
    · cases hm; exact ReplayReadsCascade.Run.not_frozen_lt (by decide)
    · cases hm; exact ReplayReadsCascade.Run.not_frozen_lt (by decide)
    · cases hm; exact ReplayReadsCascade.Run.not_frozen_lt (by decide)
    · omega
  · exact ReplayReadsCascade.Run.not_frozen_lt (by decide)
  · exact ReplayReadsCascade.Run.not_frozen_lt (by decide)

theorem cascade_rmw (j : Nat) : ∀ o i m α p, (wR.mo o)[i]? = some m → m.writer = some (α, p) →
    cascadeRun.site o i = .block j → α = cascadeRun.actorAt j := by
  intro o i m α p hm hw hs
  by_cases ho : o = oB
  · subst ho
    simp only [cascadeRun, ite_true] at hs
    change moB[i]? = some m at hm
    rcases i with _ | _ | _ | _ | i
    · cases hm; cases hw
    · cases hm; cases hw
    · cases hm; cases hw
    · cases hm; cases hw; cases hs; decide
    · cases hm
  · simp only [cascadeRun, ho, ite_false] at hs
    cases hs

theorem cascade_eventsOK : EventsOK C cascadeRun where
  coherent := wR_coherent
  oneOpen := wR_one
  current k a v hv := by
    rcases cascade_live hv with ⟨rfl, hk, m, hm, hmr⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨⟨m, hm, hmr⟩, fun i hi => ?_⟩
      change i < 4 at hi
      show ((siteR i).seen k ↔ i ≤ modB k) ∧ ∀ j, siteR i = .block j → j < 3
      rcases k with _ | _ | _ | _ | k <;> (try omega) <;>
        rcases i with _ | _ | _ | _ | i <;> first | omega | simp [siteR, EventSite.seen, modB]
    · refine ⟨⟨⟨0, none⟩, rfl, rfl⟩, fun i hi => ?_⟩
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      exact ⟨⟨fun _ => Nat.le_refl _, fun _ => trivial⟩, fun j e => by simp [cascadeRun, oB, SelectedRun.life] at e⟩
    · refine ⟨⟨⟨1, none⟩, rfl, rfl⟩, fun i hi => ?_⟩
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      exact ⟨⟨fun _ => Nat.le_refl _, fun _ => trivial⟩, fun j e => by simp [cascadeRun, oB, SelectedRun.life] at e⟩
  sameLife _ _ _ _ _ _ := rfl
  freshLife k a v hv hgap := by
    obtain ⟨x, hx, hn⟩ := hgap
    exfalso
    have hk : k + 1 ≤ 3 := by
      obtain ⟨y, hy, -⟩ := hv
      have := (List.getElem?_eq_some_iff.mp hy).1
      simp [cascadeRun, ReplayReadsCascade.Run.histR, History.cuts] at this; omega
    rcases cascade_live hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h, -⟩
    · rcases k with _ | _ | _ | k
      · cases hx; cases hn
      · cases hx; cases hn
      · cases hx; cases hn
      · omega
    · rcases k with _ | _ | _ | k
      · cases hx; cases hn
      · cases hx; cases hn
      · cases hx; cases hn
      · omega
    · omega
  frozenBlock _ _ _ _ hu _ hfu _ := absurd hfu (cascade_not_frozen hu)
  openTicket k t ht := by
    obtain ⟨x, hx, ht⟩ := ht
    rcases k with _ | _ | _ | _ | k
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx
      change t ∈ [t0] at ht
      rw [List.mem_singleton] at ht; subst ht
      refine ⟨ReplayReadsCascade.Run.cB, rfl, rfl, rfl, rfl, fun _ => rfl, show 0 < 2 by decide,
        Nat.le_refl _, fun p i hl => ?_⟩
      cases hl
      exact ⟨Nat.zero_le _, by simp [cascadeRun, siteR, EventSite.seen, ReplayReadsCascade.Run.cB]⟩
    · cases hx; exact absurd ht List.not_mem_nil
    · simp [cascadeRun, ReplayReadsCascade.Run.histR, History.cuts] at hx
  openInjective k t u ht hu _ := by
    obtain ⟨x, hx, ht⟩ := ht
    obtain ⟨y, hy, hu⟩ := hu
    rw [hx] at hy; cases hy
    rcases k with _ | _ | _ | _ | k
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx
      change t ∈ [t0] at ht
      change u ∈ [t0] at hu
      rw [List.mem_singleton] at ht hu
      rw [ht, hu]
    · cases hx; exact absurd ht List.not_mem_nil
    · simp [cascadeRun, ReplayReadsCascade.Run.histR, History.cuts] at hx
  keep _ _ _ _ := rfl
  ownActor j b hb := by
    refine ⟨?_, cascade_rmw j⟩
    rcases j with _ | _ | _ | j
    · cases hb; decide
    · cases hb; decide
    · cases hb; decide
    · simp [cascadeRun, ReplayReadsCascade.Run.histR] at hb
  opening j b t hb hm := by
    rcases j with _ | _ | _ | j
    · cases hb; cases hm
    · cases hb; cases hm
      exact ⟨ReplayReadsCascade.Run.cB, rfl, rfl, rfl, fun obs h => by cases h; exact ⟨_, rfl, rfl⟩⟩
    · cases hb; cases hm
    · simp [cascadeRun, ReplayReadsCascade.Run.histR] at hb
  landing j b t hb hm := by
    rcases j with _ | _ | _ | j
    · cases hb; cases hm
    · cases hb; cases hm
    · cases hb; cases hm
      exact ⟨ReplayReadsCascade.Run.cB, 1, 3, rfl, rfl, rfl, rfl, rfl, cascade_oneWrite _ (by decide)⟩
    · simp [cascadeRun, ReplayReadsCascade.Run.histR] at hb

/-- **The cascade projected**, for bytes encoding its entry heap: the
projected call match moves the box's current modification by two across
the cascade's block. -/
theorem cascade_projects :
    ∃ rd, ∃ p : Projection C cascadeRun [] (r (G0 rd) m₀) (trR rd),
      p.call.modAt 1 0x40 = p.call.modAt 0 0x40 + 2 := by
  obtain ⟨rd, hV⟩ := wf0
  exact ⟨rd, cascadeRun.project C (cascade_replay hV) cascade_eventsOK, rfl⟩

end Cascade

/-! ## A thaw ends the stretch -/

section Thaw

open LeanObjectModelTests.SizedHeadroom (histT wT moT cU cTT modT cellsT cellsT_some uT tT histT_count
  wT_coherent wT_one thaw_ticketMatch thawCredit thaw_entryFits thaw_sized)

/-- The box's sites in the thaw: a passing count and the entry's before
it, thread 1's landing in block 0, the thaw in block 1, thread 2's
landing in block 3. -/
def siteT : Nat → EventSite
  | 0 => .before
  | 1 => .before
  | 2 => .block 0
  | 3 => .block 1
  | _ => .block 3

def thawRun : SelectedRun where
  history := histT
  witness := wT
  site o i := if o = o40 then siteT i else .before
  incarnation := 0
  actorAt j := if j = 0 then thread1 else ⟨2, 0⟩
  positionAt _ _ := 0
  birth _ _ := 0
  modAt k _ := modT k
  index _ t := t.id

theorem thaw_live {k a : Nat} {v : Cell} (hv : thawRun.LiveAt k a v) :
    a = 0x40 ∧ k ≤ 4 ∧ ∃ m, moT[modT k]? = some m ∧ m.rc = v.rc := by
  obtain ⟨x, hx, hv⟩ := hv
  obtain ⟨rc, sp, l, rfl, m, hm, hmr⟩ := LeanObjectModelTests.SizedHeadroom.cutsT k x hx
  obtain ⟨rfl, rfl⟩ := cellsT_some hv
  have := (List.getElem?_eq_some_iff.mp hx).1
  simp [thawRun, histT, History.cuts] at this
  exact ⟨rfl, by omega, m, hm, hmr⟩

theorem thaw_oneWrite (o : Lifetime) (j : Nat) : thawRun.OneWriteIn o j := by
  intro i i' hi hi' e e'
  by_cases ho : o = o40
  · subst ho
    simp only [thawRun, ite_true] at e e'
    change i < 5 at hi
    change i' < 5 at hi'
    rcases i with _ | _ | _ | _ | _ | i <;> rcases i' with _ | _ | _ | _ | _ | i' <;>
      first | omega | (simp only [siteT, EventSite.block.injEq, reduceCtorEq] at e e' <;> omega)
  · simp only [thawRun, ho, ite_false] at e
    cases e

theorem thaw_rmw (j : Nat) : ∀ o i m α p, (wT.mo o)[i]? = some m → m.writer = some (α, p) →
    thawRun.site o i = .block j → α = thawRun.actorAt j := by
  intro o i m α p hm hw hs
  by_cases ho : o = o40
  · subst ho
    simp only [thawRun, ite_true] at hs
    change moT[i]? = some m at hm
    rcases i with _ | _ | _ | _ | _ | i
    · cases hm; cases hw
    · cases hm; cases hw
    · cases hm; cases hw; cases hs; decide
    · cases hm; cases hw
    · cases hm; cases hw; cases hs; decide
    · cases hm
  · simp only [thawRun, ho, ite_false] at hs
    cases hs

theorem thaw_eventsOK : EventsOK C thawRun where
  coherent := wT_coherent
  oneOpen := wT_one
  current k a v hv := by
    obtain ⟨rfl, hk, m, hm, hmr⟩ := thaw_live hv
    refine ⟨⟨m, hm, hmr⟩, fun i hi => ?_⟩
    change i < 5 at hi
    show ((siteT i).seen k ↔ i ≤ modT k) ∧ ∀ j, siteT i = .block j → j < 4
    rcases k with _ | _ | _ | _ | _ | k <;> (try omega) <;>
      rcases i with _ | _ | _ | _ | _ | i <;> first | omega | simp [siteT, EventSite.seen, modT]
  sameLife _ _ _ _ _ _ := rfl
  freshLife k a v hv hgap := by
    obtain ⟨x, hx, hn⟩ := hgap
    obtain ⟨rfl, -⟩ := thaw_live hv
    obtain ⟨rc, sp, l, rfl, -⟩ := LeanObjectModelTests.SizedHeadroom.cutsT k x hx
    cases hn
  frozenBlock _ _ _ _ _ _ _ _ := thaw_oneWrite _ _
  openTicket k t ht := by
    obtain ⟨x, hx, ht⟩ := ht
    rcases k with _ | _ | _ | _ | _ | k
    · cases hx
      change t ∈ [uT] at ht
      rw [List.mem_singleton] at ht; subst ht
      refine ⟨cU, rfl, rfl, rfl, rfl, fun hc => by simp [Ticket.ofCall, uT, C] at hc, trivial, Nat.le_refl _,
        fun p i hl => ?_⟩
      cases hl
      exact ⟨Nat.zero_le _, by simp [thawRun, siteT, EventSite.seen, cU]⟩
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx
      change t ∈ [tT] at ht
      rw [List.mem_singleton] at ht; subst ht
      refine ⟨cTT, rfl, rfl, rfl, rfl, fun hc => by simp [Ticket.ofCall, tT, C] at hc,
        show 1 < 3 by decide, Nat.le_refl _,
        fun p i hl => ?_⟩
      cases hl
      exact ⟨Nat.zero_le _, by simp [thawRun, siteT, EventSite.seen, cTT]⟩
    · cases hx; exact absurd ht List.not_mem_nil
    · simp [thawRun, histT, History.cuts] at hx
  openInjective k t u ht hu _ := by
    obtain ⟨x, hx, ht⟩ := ht
    obtain ⟨y, hy, hu⟩ := hu
    rw [hx] at hy; cases hy
    rcases k with _ | _ | _ | _ | _ | k
    · cases hx
      change t ∈ [uT] at ht
      change u ∈ [uT] at hu
      rw [List.mem_singleton] at ht hu
      rw [ht, hu]
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx
      change t ∈ [tT] at ht
      change u ∈ [tT] at hu
      rw [List.mem_singleton] at ht hu
      rw [ht, hu]
    · cases hx; exact absurd ht List.not_mem_nil
    · simp [thawRun, histT, History.cuts] at hx
  keep _ _ _ _ := rfl
  ownActor j b hb := by
    refine ⟨?_, thaw_rmw j⟩
    rcases j with _ | _ | _ | _ | j
    · cases hb; decide
    · cases hb; decide
    · cases hb; decide
    · cases hb; decide
    · simp [thawRun, histT] at hb
  opening j b t hb hm := by
    rcases j with _ | _ | _ | _ | j
    · cases hb; cases hm
    · cases hb; cases hm
    · cases hb; cases hm
      exact ⟨cTT, rfl, rfl, rfl, fun obs h => by cases h⟩
    · cases hb; cases hm
    · simp [thawRun, histT] at hb
  landing j b t hb hm := by
    rcases j with _ | _ | _ | _ | j
    · cases hb; cases hm
      exact ⟨cU, 1, 2, rfl, rfl, rfl, rfl, rfl, thaw_oneWrite _ _⟩
    · cases hb; cases hm
    · cases hb; cases hm
    · cases hb; cases hm
      exact ⟨cTT, 1, 4, rfl, rfl, rfl, rfl, rfl, thaw_oneWrite _ _⟩
    · simp [thawRun, histT] at hb

/-- **The thaw projected** (`CountReplay`): the all-ticket match, the
existing fixture's attributions, sized with the entry's credit, so the
budget holds. -/
def thawMatch : TicketWitnessMatch C histT wT := thawRun.ticketMatch C histT_count thaw_eventsOK

theorem thaw_budget_projected : EpisodeBudget literalWeight histT :=
  episodeBudget_of_sized histT_count thawMatch wT_coherent wT_one thawCredit thaw_entryFits
    thaw_sized.1

end Thaw

/-! ## The run model admits a run no matched replay has -/

section Tr₂

open LeanObjectModelTests.TempRunS (gc)
open LeanObjectModelTests.GetSplit (Vw)

/-- `hist₂`'s landings are in band: thread 1's from `LEAN_RC_STICKY + 1`,
the call's from `LEAN_RC_STICKY` and from `LEAN_RC_STICKY - 1`. -/
theorem hist₂_inBand : LandingInBand hist₂ := by
  intro k x b t v hx hb hm hv
  rcases k with _ | _ | _ | _ | _ | _ | k
  · cases hx; cases hb; cases hm
  · cases hx; cases hb; cases hm
  · cases hx; cases hb; cases hm
    change cells (S + 1) 0 0x40 = some v at hv
    rw [cells_40] at hv; cases hv; decide
  · cases hx; cases hb; cases hm
    change cells S 1 0x40 = some v at hv
    rw [cells_40] at hv; cases hv; decide
  · cases hx; cases hb; cases hm
  · cases hx; cases hb; cases hm
    change cells (S - 1) 2 0x40 = some v at hv
    rw [cells_40] at hv; cases hv; decide
  · simp [hist₂, hist] at hb

/-- **Any replay of `tr₂` lands the call's ticket on the box at an own
step whose pre-cut has the call's stale check in flight**: the open
ticket of the call's (`Snapshot.callTicket`) is landed by the call's next
own step (`CallImage`), with the landing label, and it is the one
targeting the box (`Snapshot.ticket_eq`). -/
theorem tr₂_lands {h : History} (hr : Replay C h [] (r Rm m₀) tr₂) {k : Nat} {st : RunStep}
    (hst : tr₂[k]? = some st) (hown : st.own = true)
    (hpend : 0 < (RunStep.last (r Rm m₀) (tr₂.take k)).g.pend.count (.staleCheck 0 0x40)) :
    ∃ b t, h.blocks[k]? = some b ∧ b.call = some .land ∧ b.motion = .lands t ∧ t.target = 0x40 := by
  have hk : k < h.blocks.length := by rw [hr.2.1]; exact (List.getElem?_eq_some_iff.mp hst).1
  obtain ⟨b, hb⟩ : ∃ b, h.blocks[k]? = some b := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨x, hx⟩ := History.cut_of_block hb
  have hcall := (hr.2.2.2.2 k x b st hx hb hst).1
  rw [hown] at hcall
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hcall.symm
  obtain ⟨x', st', hx', -, himg⟩ := hr.callImage hb hl
  rw [hx] at hx'; cases hx'
  have hwf := hr.1.1 x (List.mem_of_getElem? hx)
  obtain ⟨t, ht, -, hofc, htg⟩ := Snapshot.callTicket (hr.2.2.2.1 k x hx) hwf hpend
  obtain ⟨u, hu, hid⟩ := himg.1.1 t ht hofc
  have hrep := hr.1.2.2 k x b hx hb
  rw [hu] at hrep
  have hut := Snapshot.ticket_eq hwf ht hrep.1.1 hid
  have himg2 := himg.2
  rw [hu] at himg2
  cases l with
  | land => exact ⟨b, u, hb, hl, hu, by rw [hut, htg]⟩
  | ordinary => exact himg2.elim
  | zero a p => exact himg2.elim
  | writer w => exact himg2.elim
  | check o => exact himg2.elim
  | getCheck => exact himg2.elim
  | getLand =>
    obtain ⟨-, ⟨_, _, hrec, -⟩, -⟩ := himg2
    unfold Ticket.ofCall at hofc
    rw [hut, hofc] at hrec
    cases hrec

/-- In any replay of `tr₂`, the box is frozen at cuts 4 and 5: the run's
states fix its count there at `LEAN_RC_STICKY - 1` (`Snapshot.matches`). -/
theorem tr₂_frozen {h : History} (hr : Replay C h [] (r Rm m₀) tr₂) : FrozenCuts h 0x40 4 5 := by
  intro k h4 h5
  have hk : k ≤ h.blocks.length := by rw [hr.2.1]; simp [tr₂, tr]; omega
  obtain ⟨x, hx⟩ := History.cut_of_le hk
  have hm := (hr.2.2.2.1 k x hx).1 0x40
  obtain rfl | rfl : k = 4 ∨ k = 5 := by omega
  · have e : (if 0x40 ∈ (RunStep.last (r Rm m₀) (tr₂.take 4)).g.D then none else
        ((RunStep.last (r Rm m₀) (tr₂.take 4)).g.V.heap 0x40).map fun o => o.1.rc) = some (S - 1) := by
      rw [show (RunStep.last (r Rm m₀) (tr₂.take 4)).g.D = [] from rfl,
        show (RunStep.last (r Rm m₀) (tr₂.take 4)).g.V.heap = (Vw (S - 1) gc).heap from rfl]
      rfl
    rw [e] at hm
    obtain ⟨v, hv, hrc⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨x, v, hx, hv, by rw [hrc]; exact frozen_S1⟩
  · have e : (if 0x40 ∈ (RunStep.last (r Rm m₀) (tr₂.take 5)).g.D then none else
        ((RunStep.last (r Rm m₀) (tr₂.take 5)).g.V.heap 0x40).map fun o => o.1.rc) = some (S - 1) := by
      rw [show (RunStep.last (r Rm m₀) (tr₂.take 5)).g.D = [] from rfl,
        show (RunStep.last (r Rm m₀) (tr₂.take 5)).g.V.heap = (Vw (S - 1) gc).heap from rfl]
      rfl
    rw [e] at hm
    obtain ⟨v, hv, hrc⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨x, v, hx, hv, by rw [hrc]; exact frozen_S1⟩

/-- **The run model admits a run no matched replay has.** `tr₂` is a
`GRunS.Seq` run (from its replay `replay₂`, its landings in band), but no
replay of it, whatever its history, has a match to a coherent witness
with one open check per actor: in every replay the call lands its ticket
on the box at blocks 3 and 5 (`tr₂_lands`), the box frozen at every cut
between (`tr₂_frozen`), which `Replay.callLandings_frozen_stretch`
refutes. So no producer from `GRunS.Seq` alone can give the matches:
`GRunS.Seq` admits more runs than the matched replays, and the step from
real executions to selected runs is a separate obligation
(RUNTIME-COVERAGE, STATUS.md); given it, `tr₂` is a run of the model no
runtime execution has. -/
theorem tr₂_seq_no_matched_replay :
    GRunS.Seq C.A C.Ψ C.Q₀ C.Q C.P C.tid C.hf [] (r Rm m₀) tr₂ ∧
      ¬ ∃ (h : History) (w : C11Witness), Replay C h [] (r Rm m₀) tr₂ ∧
        Coherent w ∧ oneOpenCheck w ∧ Nonempty (CallWitnessMatch C h w) := by
  refine ⟨EpisodeReplay.seq replay₂ hist₂_inBand, ?_⟩
  rintro ⟨h, w, hr, hc, ho, ⟨link⟩⟩
  obtain ⟨b₃, t₃, h₃, c₃, m₃, a₃⟩ := tr₂_lands hr (k := 3) rfl rfl (by decide)
  obtain ⟨b₅, t₅, h₅, c₅, m₅, a₅⟩ := tr₂_lands hr (k := 5) rfl rfl (by decide)
  exact hr.callLandings_frozen_stretch link hc ho h₃ h₅ c₃ c₅ m₃ m₅ a₃ a₅ (by decide) (tr₂_frozen hr)

/-- **Hence no valid selected run replays `tr₂`.** -/
theorem tr₂_no_selected_run :
    ¬ ∃ sr : SelectedRun, Replay C sr.history [] (r Rm m₀) tr₂ ∧ EventsOK C sr := by
  rintro ⟨sr, hr, ok⟩
  let p := sr.project C hr ok
  exact tr₂_seq_no_matched_replay.2 ⟨sr.history, sr.witness, hr, ok.coherent, ok.oneOpen, ⟨p.call⟩⟩

end Tr₂

/-! ## Each validity condition rejects an annotation the others accept -/

section Rejected

open LeanObjectModelTests.SizedHeadroom (cellsT cellsT_some filter_actor_le)

/-- The validity conditions, numbered in `EventsOK`'s order. -/
def Clause (C : Context) (r : SelectedRun) : Nat → Prop
  | 0 => Coherent r.witness
  | 1 => oneOpenCheck r.witness
  | 2 => r.Current
  | 3 => r.SameLife
  | 4 => r.FreshLife
  | 5 => r.FrozenBlock
  | 6 => r.OpenTicket C
  | 7 => r.OpenInjective
  | 8 => r.Keep
  | 9 => r.OwnActor C
  | 10 => r.Opening
  | 11 => r.Landing
  | _ => True

/-- **Only condition `n` fails.** -/
def OnlyFails (C : Context) (r : SelectedRun) (n : Nat) : Prop :=
  ¬ Clause C r n ∧ ∀ m, m < 12 → m ≠ n → Clause C r m

theorem clause_of_ok {C : Context} {r : SelectedRun} (ok : EventsOK C r) : ∀ n, Clause C r n
  | 0 => ok.coherent | 1 => ok.oneOpen | 2 => ok.current | 3 => ok.sameLife | 4 => ok.freshLife
  | 5 => ok.frozenBlock | 6 => ok.openTicket | 7 => ok.openInjective | 8 => ok.keep
  | 9 => ok.ownActor | 10 => ok.opening | 11 => ok.landing | _ + 12 => trivial

theorem not_eventsOK {C : Context} {r : SelectedRun} {n : Nat} (h : OnlyFails C r n) :
    ¬ EventsOK C r :=
  fun ok => h.1 (clause_of_ok ok n)

/-- A small run on the box alone: its modifications `mo` (of every
lifetime of the box), all before the entry, the records `cs`, every block
thread 1's, every other attribution the first. -/
def tiny (h : History) (mo : List Modification) (cs : List CheckedAdd) : SelectedRun where
  history := h
  witness := ⟨fun o => if o.addr = 0x40 then mo else [], cs⟩
  site _ _ := .before
  incarnation := 0
  actorAt _ := thread1
  positionAt _ _ := 0
  birth _ _ := 0
  modAt _ _ := 0
  index _ _ := 0

/-- The box at `-2`: shared, not frozen, a passing test's. -/
def yL : Snapshot := ⟨cellsT (-2) 0, []⟩

/-- One modification of the box, at `-2`. -/
def moL : List Modification := [⟨-2, none⟩]

/-- Thread 1's stale check on the box. -/
def tX : Ticket := ⟨0, 0x40, 1, .staleCheck 1 0x40, none⟩
/-- A second stale check of thread 1's on the box. -/
def tY : Ticket := ⟨1, 0x40, 1, .staleCheck 1 0x40, none⟩
/-- Thread 1's record on the box, reading `-2`, not landed. -/
def cX : CheckedAdd := ⟨thread1, o40, 1, 0, 0, none⟩

theorem cX_coherent {mo : List Modification} (hmo : mo[0]? = some ⟨-2, none⟩)
    (hw : ∀ m ∈ mo, m.writer = none) : ∀ c, c = cX →
    0 < c.amount ∧ c.amount ≤ Layout.rcIncMax ∧
    (∃ w, ((fun o : Lifetime => if o.addr = 0x40 then mo else []) c.target)[c.source]? = some w ∧
      isUnstuckMt w.rc = true) ∧
    (∀ k w p, ((fun o : Lifetime => if o.addr = 0x40 then mo else []) c.target)[k]? = some w →
      w.writer = some (c.actor, p) → p < c.check → k ≤ c.source) ∧
    ∀ p k, c.land = some (p, k) → False := by
  intro c hc; subst hc
  refine ⟨by decide, by decide, ⟨_, hmo, by decide⟩, fun k w p hk hwr _ => ?_, fun p k h => by cases h⟩
  have := hw w (List.mem_of_getElem? hk)
  rw [this] at hwr; cases hwr

/-! ### No blocks, no tickets -/

section
variable {r : SelectedRun}

theorem live_succ_none (hb : r.history.blocks = []) {k a : Nat} {v : Cell} : ¬ r.LiveAt (k + 1) a v := by
  rintro ⟨x, hx, -⟩
  rw [History.cuts_getElem_succ, hb] at hx
  cases hx

theorem open_succ_none (hb : r.history.blocks = []) {k : Nat} {t : Ticket} : ¬ r.OpenAt (k + 1) t := by
  rintro ⟨x, hx, -⟩
  rw [History.cuts_getElem_succ, hb] at hx
  cases hx

theorem noBlocks (C : Context) (hb : r.history.blocks = []) :
    r.SameLife ∧ r.FreshLife ∧ r.FrozenBlock ∧ r.Keep ∧ r.OwnActor C ∧ r.Opening ∧ r.Landing := by
  refine ⟨fun _ _ _ _ _ h => absurd h (live_succ_none hb), fun _ _ _ h => absurd h (live_succ_none hb),
    fun _ _ _ _ _ h => absurd h (live_succ_none hb), fun _ _ _ h => absurd h (open_succ_none hb),
    fun j _ h => ?_, fun j _ _ h => ?_, fun j _ _ h => ?_⟩ <;> (rw [hb] at h; cases h)

theorem noTickets (C : Context) (ht : ∀ (k : Nat) (x : Snapshot), r.history.cuts[k]? = some x → x.opened = []) :
    r.OpenTicket C ∧ r.OpenInjective ∧ r.Keep := by
  refine ⟨fun k t ⟨x, hx, h⟩ => ?_, fun k t _ ⟨x, hx, h⟩ => ?_, fun k t ⟨x, hx, h⟩ => ?_⟩ <;>
    (rw [ht k x hx] at h; exact absurd h List.not_mem_nil)

end

/-- At entry alone, the box's one modification at `-2`, current. -/
theorem entry_current {mo : List Modification} {cs : List CheckedAdd} {l : List Ticket}
    (hmo : mo = moL) : (tiny ⟨⟨cellsT (-2) 0, l⟩, []⟩ mo cs).Current := by
  subst hmo
  intro k a v ⟨x, hx, hv⟩
  rcases k with _ | k
  · cases hx
    obtain ⟨rfl, rfl⟩ := cellsT_some hv
    refine ⟨⟨_, rfl, rfl⟩, fun i hi => ?_⟩
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact ⟨⟨fun _ => Nat.le_refl _, fun _ => trivial⟩, fun j e => by cases e⟩
  · rw [History.cuts_getElem_succ] at hx; cases hx

/-! ### 0. `coherent`: a record of amount zero -/

def badCoherent : SelectedRun := tiny ⟨yL, []⟩ moL [{ cX with amount := 0 }]

theorem badCoherent_only : OnlyFails C badCoherent 0 := by
  refine ⟨fun h => absurd (h _ List.mem_cons_self).1 (by decide), fun m hm hne => ?_⟩
  obtain ⟨h3, h4, h5, h8, h9, h10, h11⟩ := noBlocks (r := badCoherent) C rfl
  obtain ⟨h6, h7, -⟩ := noTickets (r := badCoherent) C fun k x hx => by
    rcases k with _ | k
    · cases hx; rfl
    · rw [History.cuts_getElem_succ] at hx; cases hx
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact absurd rfl hne
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · exact entry_current rfl
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### 1. `oneOpen`: one actor's two overlapping records -/

def badOneOpen : SelectedRun := tiny ⟨yL, []⟩ moL [cX, cX]

open Classical in
theorem badOneOpen_only : OnlyFails C badOneOpen 1 := by
  refine ⟨fun h => ?_, fun m hm hne => ?_⟩
  · have := h thread1 0
    simp [badOneOpen, tiny, cX] at this
  obtain ⟨h3, h4, h5, h8, h9, h10, h11⟩ := noBlocks (r := badOneOpen) C rfl
  obtain ⟨h6, h7, -⟩ := noTickets (r := badOneOpen) C fun k x hx => by
    rcases k with _ | k
    · cases hx; rfl
    · rw [History.cuts_getElem_succ] at hx; cases hx
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · intro c hc
    have hc' : c = cX := by simpa [badOneOpen, tiny] using hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := cX_coherent (mo := moL) rfl (by simp [moL]) c hc'
    exact ⟨a1, a2, a3, a4, fun p k h => (a5 p k h).elim⟩
  · exact absurd rfl hne
  · exact entry_current rfl
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### Shared devices for the runs below -/

section
variable {r : SelectedRun}

theorem live_cells {rc : Int} (hl : ∀ (k : Nat) (x : Snapshot), r.history.cuts[k]? = some x →
    x.live = cellsT rc 0 ∨ x.live = fun _ => none) {k a : Nat} {v : Cell} (hv : r.LiveAt k a v) :
    a = 0x40 ∧ v = ⟨rc, 0⟩ := by
  obtain ⟨x, hx, hv⟩ := hv
  rcases hl k x hx with e | e <;> rw [e] at hv
  · exact cellsT_some hv
  · cases hv

theorem current_L (hmo : ∀ o : Lifetime, o.addr = 0x40 → r.witness.mo o = moL)
    (hs : ∀ o i, r.site o i = .before) (hm : ∀ k a, r.modAt k a = 0)
    (hl : ∀ k a v, r.LiveAt k a v → a = 0x40 ∧ v = ⟨-2, 0⟩) : r.Current := by
  intro k a v hv
  obtain ⟨rfl, rfl⟩ := hl k a v hv
  rw [hmo (r.life k 0x40) rfl, hm]
  refine ⟨⟨_, rfl, rfl⟩, fun i hi => ?_⟩
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  rw [hs]
  exact ⟨⟨fun _ => Nat.le_refl _, fun _ => trivial⟩, fun j e => by cases e⟩

theorem coherent_L (hmo : ∀ o : Lifetime, r.witness.mo o = if o.addr = 0x40 then moL else [])
    (hc : ∀ c ∈ r.witness.checks, c.amount = 1 ∧ c.target.addr = 0x40 ∧ c.source = 0 ∧ c.land = none) :
    Coherent r.witness := by
  intro c hc'
  obtain ⟨ha, ht, hs, hl⟩ := hc c hc'
  rw [hmo, ite_eq_left ht, ha, hs]
  refine ⟨by decide, by decide, ⟨_, rfl, by decide⟩, fun k w p hk hw _ => ?_, fun p k h => by
    rw [hl] at h; cases h⟩
  rcases k with _ | k
  · cases hk; cases hw
  · cases hk

theorem quietBlocks (C : Context)
    (hb : ∀ (j : Nat) (b : Block), r.history.blocks[j]? = some b → b.motion = .ordinary ∧ b.call = none)
    (ha : ∀ j, r.actorAt j ≠ ⟨C.tid, r.incarnation⟩)
    (hw : ∀ (o : Lifetime) (i : Nat) (m : Modification) (α : ActorId) (p : Nat),
      (r.witness.mo o)[i]? = some m → m.writer = some (α, p) → False) :
    r.OwnActor C ∧ r.Opening ∧ r.Landing := by
  refine ⟨fun j b h => ?_, fun j b t h hm => ?_, fun j b t h hm => ?_⟩
  · rw [(hb j b h).2]
    exact ⟨⟨fun e => absurd e (by decide), fun e => absurd e (ha j)⟩,
      fun o i m α p hm hwr _ => (hw o i m α p hm hwr).elim⟩
  · rw [(hb j b h).1] at hm; cases hm
  · rw [(hb j b h).1] at hm; cases hm

/-- No recorded RMW: every modification's writer none. -/
theorem noWriter {mo : List Modification} (hmo : ∀ m ∈ mo, m.writer = none)
    (h : r.witness.mo = fun o => if o.addr = 0x40 then mo else []) :
    ∀ (o : Lifetime) (i : Nat) (m : Modification) (α : ActorId) (p : Nat),
      (r.witness.mo o)[i]? = some m → m.writer = some (α, p) → False := by
  intro o i m α p hm hw
  have hmem := List.mem_of_getElem? hm
  rw [h] at hmem
  simp only at hmem
  split at hmem
  · rw [hmo m hmem] at hw; cases hw
  · cases hmem

theorem frozen_none (hf : ∀ k a v, r.LiveAt k a v → ¬ Frozen v.rc) : r.FrozenBlock :=
  fun k a u _ hu _ hfu _ => absurd hfu (hf k a u hu)

end

theorem not_frozen_m2 : ¬ Frozen (-2) := ReplayReadsCascade.Run.not_frozen_lt (by decide)

/-- The box at `-2`, every cut of a history of one block. -/
theorem cuts_one {e : Snapshot} {b : Block} {k : Nat} {x : Snapshot}
    (hx : (⟨e, [b]⟩ : History).cuts[k]? = some x) : x = e ∨ x = b.post := by
  rcases k with _ | _ | k
  · cases hx; exact .inl rfl
  · cases hx; exact .inr rfl
  · simp [History.cuts] at hx

/-! ### 2. `current`: a current modification the lifetime does not have -/

def badCurrent : SelectedRun := { tiny ⟨yL, []⟩ moL [] with modAt := fun _ _ => 1 }

theorem badCurrent_only : OnlyFails C badCurrent 2 := by
  refine ⟨fun h => ?_, fun m hm hne => ?_⟩
  · obtain ⟨⟨m, hm, -⟩, -⟩ := h 0 0x40 ⟨-2, 0⟩ ⟨yL, rfl, rfl⟩
    cases hm
  obtain ⟨h3, h4, h5, h8, h9, h10, h11⟩ := noBlocks (r := badCurrent) C rfl
  obtain ⟨h6, h7, -⟩ := noTickets (r := badCurrent) C fun k x hx => by
    rcases k with _ | k
    · cases hx; rfl
    · rw [History.cuts_getElem_succ] at hx; cases hx
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · exact absurd rfl hne
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### 3. `sameLife`: an allocation changed across a block where the box is live -/

def badSameLife : SelectedRun :=
  { tiny ⟨yL, [⟨.ordinary, none, yL⟩]⟩ moL [] with birth := fun k _ => k }

theorem badSameLife_live : ∀ k a v, badSameLife.LiveAt k a v → a = 0x40 ∧ v = ⟨-2, 0⟩ :=
  fun _ _ _ => live_cells fun k x hx => by rcases cuts_one hx with rfl | rfl <;> exact .inl rfl

theorem badSameLife_only : OnlyFails C badSameLife 3 := by
  refine ⟨fun h => absurd (h 0 0x40 ⟨-2, 0⟩ ⟨-2, 0⟩ ⟨yL, rfl, rfl⟩ ⟨yL, rfl, rfl⟩) (by decide),
    fun m hm hne => ?_⟩
  obtain ⟨h9, h10, h11⟩ := quietBlocks (r := badSameLife) C (ha := fun _ => show thread1 ≠ call by decide)
    (hw := noWriter (by simp [moL]) rfl) fun j b hb => by
    rcases j with _ | j
    · cases hb; exact ⟨rfl, rfl⟩
    · simp [badSameLife, tiny] at hb
  obtain ⟨h6, h7, h8⟩ := noTickets (r := badSameLife) C fun k x hx => by
    rcases cuts_one hx with rfl | rfl <;> rfl
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · exact current_L (fun _ h => by simp [badSameLife, tiny, h]) (fun _ _ => rfl) (fun _ _ => rfl)
      badSameLife_live
  · exact absurd rfl hne
  · intro k a v hv ⟨x, hx, hn⟩
    obtain ⟨rfl, -⟩ := badSameLife_live _ _ _ hv
    rcases cuts_one hx with rfl | rfl <;> cases hn
  · exact frozen_none fun k a v hv => by rw [(badSameLife_live k a v hv).2]; exact not_frozen_m2
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### 4. `freshLife`: the box's allocation reused after a gap -/

/-- No live count. -/
def yE : Snapshot := ⟨fun _ => none, []⟩

def badFreshLife : SelectedRun :=
  tiny ⟨yL, [⟨.ordinary, none, yE⟩, ⟨.ordinary, none, yL⟩]⟩ moL []

theorem badFresh_cuts {k : Nat} {x : Snapshot} (hx : badFreshLife.history.cuts[k]? = some x) :
    (k = 0 ∧ x = yL) ∨ (k = 1 ∧ x = yE) ∨ (k = 2 ∧ x = yL) := by
  rcases k with _ | _ | _ | k
  · cases hx; exact .inl ⟨rfl, rfl⟩
  · cases hx; exact .inr (.inl ⟨rfl, rfl⟩)
  · cases hx; exact .inr (.inr ⟨rfl, rfl⟩)
  · simp [badFreshLife, tiny, History.cuts] at hx

theorem badFresh_live : ∀ k a v, badFreshLife.LiveAt k a v → a = 0x40 ∧ v = ⟨-2, 0⟩ :=
  fun _ _ _ => live_cells fun k x hx => by
    rcases badFresh_cuts hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
    · exact .inl rfl

/-- No two consecutive cuts have the box live. -/
theorem badFresh_gap {k a : Nat} {u v : Cell} (hu : badFreshLife.LiveAt k a u)
    (hv : badFreshLife.LiveAt (k + 1) a v) : False := by
  obtain ⟨x, hx, hxu⟩ := hu
  obtain ⟨y, hy, hyv⟩ := hv
  rcases badFresh_cuts hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases badFresh_cuts hy with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
    · cases h
    · cases hyv
    · cases h
  · cases hxu
  · rcases badFresh_cuts hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem badFreshLife_only : OnlyFails C badFreshLife 4 := by
  refine ⟨fun h => (h 1 0x40 ⟨-2, 0⟩ ⟨yL, rfl, rfl⟩ ⟨yE, rfl, rfl⟩).1 0 ⟨-2, 0⟩ (by decide) ⟨yL, rfl, rfl⟩ rfl,
    fun m hm hne => ?_⟩
  obtain ⟨h9, h10, h11⟩ := quietBlocks (r := badFreshLife) C (ha := fun _ => show thread1 ≠ call by decide)
    (hw := noWriter (by simp [moL]) rfl) fun j b hb => by
    rcases j with _ | _ | j
    · cases hb; exact ⟨rfl, rfl⟩
    · cases hb; exact ⟨rfl, rfl⟩
    · simp [badFreshLife, tiny] at hb
  obtain ⟨h6, h7, h8⟩ := noTickets (r := badFreshLife) C fun k x hx => by
    rcases badFresh_cuts hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · exact current_L (fun _ h => by simp [badFreshLife, tiny, h]) (fun _ _ => rfl) (fun _ _ => rfl)
      badFresh_live
  · exact fun _ _ _ _ hu hv => (badFresh_gap hu hv).elim
  · exact absurd rfl hne
  · exact fun _ _ _ _ hu hv => (badFresh_gap hu hv).elim
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### `freshLife`: an initialization written before its adoption

A new object's count is written raw (`AllocStep.init`) before the object
is adopted and live at a cut (`AllocStep.adopt`), so its initialization,
the lifetime's first modification, can be seen at the cut before the
adopting block: here (`initRun`'s choice) in an earlier block; it could
as well be `.before` the entry. `freshLife` admits that
(`initFresh_eventsOK`) and still rejects a later modification seen there
(`badFreshSeen_only`). -/

/-- A box absent at cuts 0 and 1 and live at 2 at the count `rc`: its
modifications `mo` all in block 0 (the raw initialization's), the current
one `cur`. -/
def initRun (mo : List Modification) (cur : Nat) (rc : Int) : SelectedRun :=
  { tiny ⟨yE, [⟨.ordinary, none, yE⟩, ⟨.ordinary, none, ⟨cellsT rc 0, []⟩⟩]⟩ mo [] with
    site := fun _ _ => .block 0, modAt := fun _ _ => cur }

/-- The initialization alone, at the count `1` an adoption requires
(`AllocStep.adopt`), the box live at it after the adoption. -/
def initFresh : SelectedRun := initRun [⟨1, none⟩] 0 1

/-- The initialization (`1`) and a later write (`-2`), both in block 0. -/
def badFreshSeen : SelectedRun := initRun [⟨1, none⟩, ⟨-2, none⟩] 1 (-2)

section
variable {mo : List Modification} {cur : Nat} {rc : Int}

theorem init_cuts {k : Nat} {x : Snapshot} (hx : (initRun mo cur rc).history.cuts[k]? = some x) :
    (k ≤ 1 ∧ x = yE) ∨ (k = 2 ∧ x = ⟨cellsT rc 0, []⟩) := by
  rcases k with _ | _ | _ | k
  · cases hx; exact .inl ⟨by decide, rfl⟩
  · cases hx; exact .inl ⟨by decide, rfl⟩
  · cases hx; exact .inr ⟨rfl, rfl⟩
  · simp [initRun, tiny, History.cuts] at hx

theorem init_live {k a : Nat} {v : Cell} (hv : (initRun mo cur rc).LiveAt k a v) :
    k = 2 ∧ a = 0x40 ∧ v = ⟨rc, 0⟩ := by
  obtain ⟨x, hx, hv⟩ := hv
  rcases init_cuts hx with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · cases hv
  · exact ⟨rfl, cellsT_some hv⟩

theorem init_gap {k a : Nat} {u v : Cell} (hu : (initRun mo cur rc).LiveAt k a u)
    (hv : (initRun mo cur rc).LiveAt (k + 1) a v) : False := by
  have := (init_live hu).1
  have := (init_live hv).1
  omega

/-- No ticket and the box never live at two consecutive cuts: `openTicket`,
`openInjective`, `keep`, `sameLife` and `frozenBlock`. -/
theorem init_rest :
    (initRun mo cur rc).OpenTicket C ∧ (initRun mo cur rc).OpenInjective ∧ (initRun mo cur rc).Keep ∧
      (initRun mo cur rc).SameLife ∧ (initRun mo cur rc).FrozenBlock := by
  obtain ⟨h6, h7, h8⟩ := noTickets (r := initRun mo cur rc) C fun k x hx => by
    rcases init_cuts hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  exact ⟨h6, h7, h8, fun _ _ _ _ hu hv => (init_gap hu hv).elim,
    fun _ _ _ _ hu hv => (init_gap hu hv).elim⟩

end

theorem initFresh_blocks :
    initFresh.OwnActor C ∧ initFresh.Opening ∧ initFresh.Landing :=
  quietBlocks (r := initFresh) C (ha := fun _ => show thread1 ≠ call by decide)
    (hw := noWriter (mo := [⟨1, none⟩]) (by simp) rfl) fun j b hb => by
    rcases j with _ | _ | j
    · cases hb; exact ⟨rfl, rfl⟩
    · cases hb; exact ⟨rfl, rfl⟩
    · simp [initFresh, initRun, tiny] at hb

/-- **An initialization before its adoption is admitted**: the box's only
modification, its initialization, sited in block 0, is seen at cut 1,
where the box is not yet live, and the run is valid. -/
theorem initFresh_eventsOK : EventsOK C initFresh := by
  obtain ⟨h6, h7, h8, h3, h5⟩ := init_rest (mo := [⟨1, none⟩]) (cur := 0) (rc := 1)
  obtain ⟨h9, h10, h11⟩ := initFresh_blocks
  refine ⟨fun _ h => absurd h List.not_mem_nil,
    fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide), ?_, h3, ?_, h5, h6, h7, h8,
    h9, h10, h11⟩
  · intro k a v hv
    obtain ⟨rfl, rfl, rfl⟩ := init_live hv
    rw [show initFresh.witness.mo (initFresh.life 2 0x40) = [⟨1, none⟩] from rfl]
    refine ⟨⟨_, rfl, rfl⟩, fun i hi => ?_⟩
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact ⟨⟨fun _ => Nat.le_refl _, fun _ => show 0 < 2 by decide⟩,
      fun j e => by cases e; exact show 0 < 2 by decide⟩
  · intro k a v hv _
    obtain ⟨hk, rfl, -⟩ := init_live hv
    refine ⟨fun j u _ hu => absurd (init_live hu).1 (by omega), fun i hi0 hi => ?_⟩
    change i < 1 at hi
    omega

/-- The initialization is seen at the cut before the adopting block. -/
theorem initFresh_seen_early : (initFresh.site (initFresh.life 2 0x40) 0).seen 1 :=
  show 0 < 1 by decide

/-- **A later modification seen before the adopting block is rejected**,
`freshLife` alone failing. -/
theorem badFreshSeen_only : OnlyFails C badFreshSeen 4 := by
  refine ⟨fun h => (h 1 0x40 ⟨-2, 0⟩ ⟨_, rfl, rfl⟩ ⟨yE, rfl, rfl⟩).2 1 (by decide) (by decide)
      (show 0 < 1 by decide), fun m hm hne => ?_⟩
  obtain ⟨h6, h7, h8, h3, h5⟩ := init_rest (mo := [⟨1, none⟩, ⟨-2, none⟩]) (cur := 1) (rc := -2)
  obtain ⟨h9, h10, h11⟩ := quietBlocks (r := badFreshSeen) C
    (ha := fun _ => show thread1 ≠ call by decide)
    (hw := noWriter (mo := [⟨1, none⟩, ⟨-2, none⟩]) (by simp) rfl) fun j b hb => by
    rcases j with _ | _ | j
    · cases hb; exact ⟨rfl, rfl⟩
    · cases hb; exact ⟨rfl, rfl⟩
    · simp [badFreshSeen, initRun, tiny] at hb
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · intro k a v hv
    obtain ⟨rfl, rfl, rfl⟩ := init_live hv
    rw [show badFreshSeen.witness.mo (badFreshSeen.life 2 0x40) = [⟨1, none⟩, ⟨-2, none⟩] from rfl]
    refine ⟨⟨_, rfl, rfl⟩, fun i hi => ?_⟩
    change i < 2 at hi
    refine ⟨⟨fun _ => show i ≤ 1 by omega, fun _ => show 0 < 2 by decide⟩,
      fun j e => ?_⟩
    cases e; exact show 0 < 2 by decide
  · exact h3
  · exact absurd rfl hne
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### 5. `frozenBlock`: two modifications in a block between frozen counts -/

/-- The box frozen at `LEAN_RC_STICKY`. -/
def yF : Snapshot := ⟨cellsT S 0, []⟩
def moF : List Modification := [⟨S, none⟩, ⟨S, none⟩, ⟨S, none⟩]

def badFrozenBlock : SelectedRun :=
  { tiny ⟨yF, [⟨.ordinary, none, yF⟩]⟩ moF [] with
    site := fun _ i => if i = 0 then .before else .block 0
    modAt := fun k _ => if k = 0 then 0 else 2 }

theorem badFrozen_live : ∀ k a v, badFrozenBlock.LiveAt k a v → a = 0x40 ∧ v = ⟨S, 0⟩ :=
  fun _ _ _ => live_cells fun k x hx => by rcases cuts_one hx with rfl | rfl <;> exact .inl rfl

theorem badFrozenBlock_only : OnlyFails C badFrozenBlock 5 := by
  refine ⟨fun h => ?_, fun m hm hne => ?_⟩
  · have := h 0 0x40 ⟨S, 0⟩ ⟨S, 0⟩ ⟨yF, rfl, rfl⟩ ⟨yF, rfl, rfl⟩ frozen_S frozen_S 1 2 (by decide)
      (by decide) rfl rfl
    cases this
  obtain ⟨h9, h10, h11⟩ := quietBlocks (r := badFrozenBlock) C (ha := fun _ => show thread1 ≠ call by decide)
    (hw := noWriter (by simp [moF]) rfl) fun j b hb => by
    rcases j with _ | j
    · cases hb; exact ⟨rfl, rfl⟩
    · simp [badFrozenBlock, tiny] at hb
  obtain ⟨h6, h7, h8⟩ := noTickets (r := badFrozenBlock) C fun k x hx => by
    rcases cuts_one hx with rfl | rfl <;> rfl
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · intro k a v hv
    obtain ⟨rfl, rfl⟩ := badFrozen_live k a v hv
    have hk : k ≤ 1 := by
      obtain ⟨x, hx, -⟩ := hv
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp [badFrozenBlock, tiny, History.cuts] at this; omega
    refine ⟨?_, fun i hi => ?_⟩
    · rcases k with _ | _ | k
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · omega
    · change i < 3 at hi
      show ((if i = 0 then EventSite.before else .block 0).seen k ↔ i ≤ (if k = 0 then 0 else 2)) ∧
        ∀ j, (if i = 0 then EventSite.before else .block 0) = .block j → j < 1
      rcases k with _ | _ | k <;> (try omega) <;>
        rcases i with _ | _ | _ | i <;> first | omega | simp [EventSite.seen]
  · exact fun _ _ _ _ _ _ => rfl
  · intro k a v hv ⟨x, hx, hn⟩
    obtain ⟨rfl, -⟩ := badFrozen_live _ _ _ hv
    rcases cuts_one hx with rfl | rfl <;> cases hn
  · exact absurd rfl hne
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### 6. `openTicket`: an open ticket with no record -/

def badOpenTicket : SelectedRun := tiny ⟨⟨cellsT (-2) 0, [tX]⟩, []⟩ moL []

theorem badOpenTicket_only : OnlyFails C badOpenTicket 6 := by
  refine ⟨fun h => ?_, fun m hm hne => ?_⟩
  · obtain ⟨c, hc, -⟩ := h 0 tX ⟨_, rfl, List.mem_singleton_self _⟩
    cases hc
  obtain ⟨h3, h4, h5, h8, h9, h10, h11⟩ := noBlocks (r := badOpenTicket) C rfl
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · exact entry_current rfl
  · exact h3
  · exact h4
  · exact h5
  · exact absurd rfl hne
  · intro k t u ⟨x, hx, ht⟩ ⟨y, hy, hu⟩ _
    rw [hx] at hy; cases hy
    rcases k with _ | k
    · cases hx
      change t ∈ [tX] at ht
      change u ∈ [tX] at hu
      rw [List.mem_singleton] at ht hu
      rw [ht, hu]
    · rw [History.cuts_getElem_succ] at hx; cases hx
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### 7. `openInjective`: two open tickets sharing one record -/

def badOpenInjective : SelectedRun := tiny ⟨⟨cellsT (-2) 0, [tX, tY]⟩, []⟩ moL [cX]

theorem badOpenInjective_only : OnlyFails C badOpenInjective 7 := by
  refine ⟨fun h => ?_, fun m hm hne => ?_⟩
  · have := h 0 tX tY ⟨_, rfl, show tX ∈ [tX, tY] by simp⟩ ⟨_, rfl, show tY ∈ [tX, tY] by simp⟩ rfl
    cases this
  obtain ⟨h3, h4, h5, h8, h9, h10, h11⟩ := noBlocks (r := badOpenInjective) C rfl
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact coherent_L (fun _ => rfl) fun c hc => by
      simp only [badOpenInjective, tiny, List.mem_singleton] at hc; subst hc
      exact ⟨rfl, rfl, rfl, rfl⟩
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · exact entry_current rfl
  · exact h3
  · exact h4
  · exact h5
  · intro k t ⟨x, hx, ht⟩
    rcases k with _ | k
    · cases hx
      change t ∈ [tX, tY] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨cX, rfl, rfl, rfl, rfl, fun hc => by simp [Ticket.ofCall, tX, C] at hc, trivial,
        Nat.le_refl _,
          fun p i h => by cases h⟩
      · exact ⟨cX, rfl, rfl, rfl, rfl, fun hc => by simp [Ticket.ofCall, tY, C] at hc, trivial,
        Nat.le_refl _,
          fun p i h => by cases h⟩
    · rw [History.cuts_getElem_succ] at hx; cases hx
  · exact absurd rfl hne
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### 8. `keep`: a ticket's record changed while it stays open -/

/-- Thread 1's next incarnation's record on the box. -/
def cY : CheckedAdd := ⟨⟨1, 1⟩, o40, 1, 0, 0, none⟩
def yX : Snapshot := ⟨cellsT (-2) 0, [tX]⟩

def badKeep : SelectedRun :=
  { tiny ⟨yX, [⟨.ordinary, none, yX⟩]⟩ moL [cX, cY] with index := fun k _ => k }

open Classical in
theorem badKeep_only : OnlyFails C badKeep 8 := by
  refine ⟨fun h => ?_, fun m hm hne => ?_⟩
  · have := h 0 tX ⟨yX, rfl, List.mem_singleton_self _⟩ ⟨yX, rfl, List.mem_singleton_self _⟩
    cases this
  obtain ⟨h9, h10, h11⟩ := quietBlocks (r := badKeep) C (ha := fun _ => show thread1 ≠ call by decide)
    (hw := noWriter (by simp [moL]) rfl) fun j b hb => by
    rcases j with _ | j
    · cases hb; exact ⟨rfl, rfl⟩
    · simp [badKeep, tiny] at hb
  have hlive : ∀ k a v, badKeep.LiveAt k a v → a = 0x40 ∧ v = ⟨-2, 0⟩ :=
    fun _ _ _ => live_cells fun k x hx => by rcases cuts_one hx with rfl | rfl <;> exact .inl rfl
  have hopen : ∀ k t, badKeep.OpenAt k t → t = tX ∧ k ≤ 1 := by
    intro k t ⟨x, hx, ht⟩
    have hk : k ≤ 1 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp [badKeep, tiny, History.cuts] at this; omega
    rcases cuts_one hx with rfl | rfl <;> exact ⟨List.mem_singleton.mp ht, hk⟩
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact coherent_L (fun _ => rfl) fun c hc => by
      simp only [badKeep, tiny, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact fun a _ => filter_actor_le (a := a) (fun c h => (of_decide_eq_true h).1) (by decide)
  · exact current_L (fun _ h => by simp [badKeep, tiny, h]) (fun _ _ => rfl) (fun _ _ => rfl) hlive
  · exact fun _ _ _ _ _ _ => rfl
  · intro k a v hv ⟨x, hx, hn⟩
    obtain ⟨rfl, -⟩ := hlive _ _ _ hv
    rcases cuts_one hx with rfl | rfl <;> cases hn
  · exact frozen_none fun k a v hv => by rw [(hlive k a v hv).2]; exact not_frozen_m2
  · intro k t ht
    obtain ⟨rfl, hk⟩ := hopen k t ht
    rcases k with _ | _ | k
    · exact ⟨cX, rfl, rfl, rfl, rfl, fun hc => by simp [Ticket.ofCall, tX, C] at hc, trivial,
        Nat.le_refl _,
        fun p i h => by cases h⟩
    · exact ⟨cY, rfl, rfl, rfl, rfl, fun hc => by simp [Ticket.ofCall, tX, C] at hc, trivial,
        Nat.le_refl _,
        fun p i h => by cases h⟩
    · omega
  · intro k t u ht hu _
    rw [(hopen k t ht).1, (hopen k u hu).1]
  · exact absurd rfl hne
  · exact h9
  · exact h10
  · exact h11
  · omega

/-! ### 9. `ownActor`: the call's block attributed to another thread -/

def badOwnActor : SelectedRun :=
  { tiny ⟨yL, [⟨.ordinary, some .ordinary, yL⟩]⟩ moL [] with actorAt := fun _ => thread1 }

theorem badOwnActor_only : OnlyFails C badOwnActor 9 := by
  refine ⟨fun h => absurd ((h 0 _ rfl).1.mp rfl) (by decide), fun m hm hne => ?_⟩
  have hlive : ∀ k a v, badOwnActor.LiveAt k a v → a = 0x40 ∧ v = ⟨-2, 0⟩ :=
    fun _ _ _ => live_cells fun k x hx => by rcases cuts_one hx with rfl | rfl <;> exact .inl rfl
  obtain ⟨h6, h7, h8⟩ := noTickets (r := badOwnActor) C fun k x hx => by
    rcases cuts_one hx with rfl | rfl <;> rfl
  have hord : ∀ (j : Nat) (b : Block), badOwnActor.history.blocks[j]? = some b → b.motion = .ordinary := by
    intro j b hb
    rcases j with _ | j
    · cases hb; rfl
    · simp [badOwnActor, tiny] at hb
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · exact current_L (fun _ h => by simp [badOwnActor, tiny, h]) (fun _ _ => rfl) (fun _ _ => rfl) hlive
  · exact fun _ _ _ _ _ _ => rfl
  · intro k a v hv ⟨x, hx, hn⟩
    obtain ⟨rfl, -⟩ := hlive _ _ _ hv
    rcases cuts_one hx with rfl | rfl <;> cases hn
  · exact frozen_none fun k a v hv => by rw [(hlive k a v hv).2]; exact not_frozen_m2
  · exact h6
  · exact h7
  · exact h8
  · exact absurd rfl hne
  · intro j b t hb hm; rw [hord j b hb] at hm; cases hm
  · intro j b t hb hm; rw [hord j b hb] at hm; cases hm
  · omega

/-! ### 10. `opening`: a call check observing a count its source does not have -/

/-- The call's record on the box, reading `-2`. -/
def cZ : CheckedAdd := ⟨call, o40, 1, 0, 0, none⟩
def yC : Snapshot := ⟨cellsT (-2) 0, [t0]⟩

def badOpening : SelectedRun :=
  { tiny ⟨yL, [⟨.opens t0, some (.check (-3)), yC⟩]⟩ moL [cZ] with actorAt := fun _ => call }

theorem badOpening_only : OnlyFails C badOpening 10 := by
  refine ⟨fun h => ?_, fun m hm hne => ?_⟩
  · obtain ⟨c, hc, -, -, hobs⟩ := h 0 _ t0 rfl rfl
    cases hc
    obtain ⟨m, hm, hrc⟩ := hobs (-3) rfl
    cases hm
    cases hrc
  have hlive : ∀ k a v, badOpening.LiveAt k a v → a = 0x40 ∧ v = ⟨-2, 0⟩ :=
    fun _ _ _ => live_cells fun k x hx => by rcases cuts_one hx with rfl | rfl <;> exact .inl rfl
  have hopen : ∀ k t, badOpening.OpenAt k t → t = t0 ∧ k = 1 := by
    intro k t ⟨x, hx, ht⟩
    rcases k with _ | _ | k
    · cases hx; exact absurd ht List.not_mem_nil
    · cases hx; exact ⟨List.mem_singleton.mp ht, rfl⟩
    · simp [badOpening, tiny, History.cuts] at hx
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact coherent_L (fun _ => rfl) fun c hc => by
      simp only [badOpening, tiny, List.mem_singleton] at hc; subst hc
      exact ⟨rfl, rfl, rfl, rfl⟩
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · exact current_L (fun _ h => by simp [badOpening, tiny, h]) (fun _ _ => rfl) (fun _ _ => rfl) hlive
  · exact fun _ _ _ _ _ _ => rfl
  · intro k a v hv ⟨x, hx, hn⟩
    obtain ⟨rfl, -⟩ := hlive _ _ _ hv
    rcases cuts_one hx with rfl | rfl <;> cases hn
  · exact frozen_none fun k a v hv => by rw [(hlive k a v hv).2]; exact not_frozen_m2
  · intro k t ht
    obtain ⟨rfl, rfl⟩ := hopen k t ht
    exact ⟨cZ, rfl, rfl, rfl, rfl, fun _ => rfl, trivial, Nat.le_refl _, fun p i h => by cases h⟩
  · intro k t u ht hu _
    rw [(hopen k t ht).1, (hopen k u hu).1]
  · intro k t _ hu
    obtain ⟨-, h⟩ := hopen (k + 1) t hu
    obtain ⟨-, h'⟩ := hopen k t ‹_›
    omega
  · intro j b hb
    rcases j with _ | j
    · cases hb; exact ⟨by decide, fun o i m α p hm hw _ => noWriter (by simp [moL]) rfl o i m α p hm hw |>.elim⟩
    · simp [badOpening, tiny] at hb
  · exact absurd rfl hne
  · intro j b t hb hm
    rcases j with _ | j
    · cases hb; cases hm
    · simp [badOpening, tiny] at hb
  · omega

/-! ### 11. `landing`: a landing whose record has no RMW -/

/-- Thread 1's landing's post-cut: the box at `-3`. -/
def yL3 : Snapshot := ⟨cellsT (-3) 0, []⟩
/-- The box's modifications: `-2` before the entry, `-3` in block 0. -/
def moL3 : List Modification := [⟨-2, none⟩, ⟨-3, none⟩]

/-- Thread 1's ticket landed (a valid count replay, `badLanding_count`),
its record not landed. -/
def badLanding : SelectedRun :=
  { tiny ⟨yX, [⟨.lands tX, none, yL3⟩]⟩ moL3 [cX] with
    site := fun _ i => if i = 0 then .before else .block 0
    modAt := fun k _ => k }

open Classical in
theorem badLanding_count : CountReplay badLanding.history := by
  refine ⟨fun x hx => ?_, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · simp only [badLanding, tiny, History.cuts, List.map, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact LeanObjectModelTests.SizedHeadroom.snapT_wf (by unfold RcRange; decide)
        ReplayReadsCascade.Run.shared_m2 (by decide) fun t ht => by
          rw [List.mem_singleton.mp ht]; exact ⟨⟨by decide, by decide, rfl⟩, rfl⟩
    · exact LeanObjectModelTests.SizedHeadroom.snapT_wf (by unfold RcRange; decide)
        ReplayReadsCascade.Run.shared_m3 List.nodup_nil fun t ht => absurd ht List.not_mem_nil
  · obtain ⟨rfl, rfl⟩ := cellsT_some hv
    exact ⟨fun h => absurd h not_frozen_m2, fun _ => rfl⟩
  · rcases k with _ | k
    · cases hx; cases hb
      refine ⟨⟨List.mem_singleton_self _, by decide, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
      obtain ⟨rfl, rfl⟩ := cellsT_some hv
      show (_ ∧ _)
      have hn : (Move.lands tX).amountAt 0x40 = 1 := rfl
      simp only [hn]
      refine ⟨⟨ReplayReadsCascade.Run.shared_m2, by decide⟩, ?_⟩
      rw [ite_eq_right (ReplayReadsCascade.Run.not_frozen_lt (by decide))]
    · simp [badLanding, tiny] at hb

theorem badLanding_only : OnlyFails C badLanding 11 := by
  refine ⟨fun h => ?_, fun m hm hne => ?_⟩
  · obtain ⟨c, p, i, hc, -, -, hl, -⟩ := h 0 _ tX rfl rfl
    cases hc
    cases hl
  have hlive : ∀ k a v, badLanding.LiveAt k a v →
      a = 0x40 ∧ ((k = 0 ∧ v = ⟨-2, 0⟩) ∨ (k = 1 ∧ v = ⟨-3, 0⟩)) := by
    intro k a v ⟨x, hx, hv⟩
    rcases k with _ | _ | k
    · cases hx; obtain ⟨rfl, rfl⟩ := cellsT_some hv; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · cases hx; obtain ⟨rfl, rfl⟩ := cellsT_some hv; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
    · simp [badLanding, tiny, History.cuts] at hx
  have hopen : ∀ k t, badLanding.OpenAt k t → t = tX ∧ k = 0 := by
    intro k t ⟨x, hx, ht⟩
    rcases k with _ | _ | k
    · cases hx; exact ⟨List.mem_singleton.mp ht, rfl⟩
    · cases hx; exact absurd ht List.not_mem_nil
    · simp [badLanding, tiny, History.cuts] at hx
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · intro c hc
    simp only [badLanding, tiny, List.mem_singleton] at hc; subst hc
    refine ⟨by decide, by decide, ⟨_, rfl, by decide⟩, fun k w p hk hw _ => ?_, fun p k h => by
      cases h⟩
    rcases k with _ | _ | k
    · cases hk; cases hw
    · cases hk; cases hw
    · cases hk
  · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (by decide)
  · intro k a v hv
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hlive k a v hv
    · refine ⟨⟨_, rfl, rfl⟩, fun i hi => ?_⟩
      change i < 2 at hi
      rcases i with _ | _ | i
      · exact ⟨⟨fun _ => Nat.le_refl _, fun _ => trivial⟩, fun j e => by cases e⟩
      · exact ⟨⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (by decide)⟩,
          fun j e => by cases e; decide⟩
      · omega
    · refine ⟨⟨_, rfl, rfl⟩, fun i hi => ?_⟩
      change i < 2 at hi
      rcases i with _ | _ | i
      · exact ⟨⟨fun _ => Nat.zero_le _, fun _ => trivial⟩, fun j e => by cases e⟩
      · exact ⟨⟨fun _ => Nat.le_refl _, fun _ => Nat.zero_lt_one⟩, fun j e => by cases e; decide⟩
      · omega
  · exact fun _ _ _ _ _ _ => rfl
  · intro k a v hv ⟨x, hx, hn⟩
    obtain ⟨rfl, -⟩ := hlive _ _ _ hv
    rcases cuts_one hx with rfl | rfl <;> cases hn
  · refine frozen_none fun k a v hv => ?_
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hlive k a v hv
    · exact not_frozen_m2
    · exact ReplayReadsCascade.Run.not_frozen_lt (by decide)
  · intro k t ht
    obtain ⟨rfl, rfl⟩ := hopen k t ht
    exact ⟨cX, rfl, rfl, rfl, rfl, fun hc => by simp [Ticket.ofCall, tX, C] at hc, trivial,
        Nat.le_refl _,
      fun p i h => by cases h⟩
  · intro k t u ht hu _
    rw [(hopen k t ht).1, (hopen k u hu).1]
  · intro k t _ hu
    obtain ⟨-, h⟩ := hopen (k + 1) t hu
    omega
  · intro j b hb
    rcases j with _ | j
    · cases hb; exact ⟨by decide, fun o i m α p hm hw _ => noWriter (by simp [moL3]) rfl o i m α p hm hw |>.elim⟩
    · simp [badLanding, tiny] at hb
  · intro j b t hb hm
    rcases j with _ | j
    · cases hb; cases hm
    · simp [badLanding, tiny] at hb
  · exact absurd rfl hne
  · omega

/-- **No condition follows from the others**: each of the twelve runs
above fails exactly one. -/
theorem each_condition_needed :
    OnlyFails C badCoherent 0 ∧ OnlyFails C badOneOpen 1 ∧ OnlyFails C badCurrent 2 ∧
      OnlyFails C badSameLife 3 ∧ OnlyFails C badFreshLife 4 ∧ OnlyFails C badFrozenBlock 5 ∧
      OnlyFails C badOpenTicket 6 ∧ OnlyFails C badOpenInjective 7 ∧ OnlyFails C badKeep 8 ∧
      OnlyFails C badOwnActor 9 ∧ OnlyFails C badOpening 10 ∧ OnlyFails C badLanding 11 :=
  ⟨badCoherent_only, badOneOpen_only, badCurrent_only, badSameLife_only, badFreshLife_only,
    badFrozenBlock_only, badOpenTicket_only, badOpenInjective_only, badKeep_only, badOwnActor_only,
    badOpening_only, badLanding_only⟩

theorem badLanding_rejected : ¬ EventsOK C badLanding := not_eventsOK badLanding_only

theorem badFreshSeen_rejected : ¬ EventsOK C badFreshSeen := not_eventsOK badFreshSeen_only

end Rejected

end LeanObjectModelTests.SelectedExecution
