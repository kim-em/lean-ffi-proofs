/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.SelectedExecution

/-!
# A selected run's count replay, derived prefix by prefix (SELECTED-EXECUTION)

`SelectedRun.ticketMatch` and `SelectedRun.project` take `CountReplay`
and `Replay` as given. This file derives them from local premises, so
that no premise assumes the band it is used to prove:
- the workload's size stated over the run's own fields (`SelectedRun.Sized`,
  `SelectedRun.EntryFits`), before any match exists;
- the run's prefixes (`SelectedRun.restrict`), which keep the witness and
  every attribution and re-site the dropped blocks' modifications after
  the last cut, so that each prefix is a valid selected run again
  (`restrict_eventsOK`) and as sized (`restrict_sized`);
- the per-prefix induction (`countReplay_restrict`): from a count replay
  of the `k`-block prefix, its budget (`episodeBudget_of_sized`) puts block
  `k`'s landing in band (`landingGuardAt`, its ticket open at cut `k` by
  `Faithful.landsOpen`), and a local replay of block `k` extends the replay;
- the run's `Replay` assembled from a count replay and the image's facts
  (`replay_iff_image`).

**Nothing here is trusted.** The definitions are listed in docs/TRUST.md's
coverage block. Four of them state, in Lean, the claims of the
selected-execution correspondence row (RUNTIME-COVERAGE, STATUS.md),
pending Kim's ruling:
- `SelectedRun.EntryOK` (the entry);
- `SelectedRun.LocalReplay` (each block's replay from a valid prefix);
- `SelectedRun.Faithful` (the properties `EventsOK` does not check, as
  far as a selected run records them);
- `SelectedRun.ImageFacts` (the image's facts).

They are carried only as hypotheses: nothing here shows that a real
execution satisfies them.

`SelectedRun.landedActors`, `openActorsAt`, `charge`, `Sized` and
`EntryFits` copy `TicketWitnessMatch`'s with the match's fields replaced
by the run's. Each is bridged to its counterpart by definitional
equality (`ticketMatch_landedActors`, `ticketMatch_openActorsAt` and
`ticketMatch_charge` by `rfl`, `ticketMatch_sized` and
`ticketMatch_entryFits` by `Iff.rfl`), so an edit of either side alone
fails the build unless it keeps the two definitionally equal.
`ImageFacts` copies `Replay`'s last four conjuncts, with the bridge
`replay_iff_image`, also `Iff.rfl`.
-/

@[expose] public section

namespace LeanObjectModel
namespace EpisodeReplay

open ActorWitness

namespace SelectedRun

variable (r : SelectedRun)

/-! ## The workload's size, over the run's fields -/

open Classical in
/-- **The actors of the stretch's landings** (not trusted): a copy of
`TicketWitnessMatch.landedActors` over the run's `index`; the bridges are
`ticketMatch_landedActors` and `ticketMatch_sized`. -/
noncomputable def landedActors (k a : Nat) : List ActorId :=
  (landedBlocks r.history a k).filterMap fun j =>
    (r.history.landTicket j).bind fun t => (r.witness.checks[r.index j t]?).map CheckedAdd.actor

/-- **The actors with a ticket open on a count at a cut** (not trusted): a
copy of `TicketWitnessMatch.openActorsAt` over the run's `index`; the
bridges are `ticketMatch_openActorsAt` and `ticketMatch_sized`. -/
def openActorsAt (k : Nat) (x : Snapshot) (a : Nat) : List ActorId :=
  (x.opened.filter fun t => t.target == a).filterMap fun t =>
    (r.witness.checks[r.index k t]?).map CheckedAdd.actor

open Classical in
/-- **The workload's charge on a count at a cut** (not trusted): a copy of
`TicketWitnessMatch.charge` over the run's fields; the bridges are
`ticketMatch_charge` and `ticketMatch_sized`. -/
noncomputable def charge (p : WorkloadCredits) (k : Nat) (x : Snapshot) (a : Nat) : Nat :=
  (if frozenAtCut r.history a k ∧ stretchStart r.history a k = 0 then p.entryCap (r.life 0 a) else 0) +
    Layout.rcIncMax * (distinctCount (r.landedActors k a) + distinctCount (r.openActorsAt k x a))

/-- **A sized workload** (not trusted: a premise on the workload): a copy
of `TicketWitnessMatch.Sized` over the run's fields, stated before any
match exists; the bridge is `ticketMatch_sized`. -/
def Sized (p : WorkloadCredits) : Prop :=
  ∀ (k : Nat) (x : Snapshot) (a : Nat) (v : Cell), r.history.cuts[k]? = some x → x.live a = some v →
    r.charge p k x a ≤ headroomIncs * Layout.rcIncMax

/-- **The entry spend within its cap** (not trusted: a premise on the
workload): a copy of `TicketWitnessMatch.EntryFits` over the run's
`birth`; the bridge is `ticketMatch_entryFits`. -/
def EntryFits (p : WorkloadCredits) : Prop :=
  ∀ a v, r.history.entry.live a = some v → Frozen v.rc → v.spent ≤ p.entryCap (r.life 0 a)

/-! ## The correspondence's claims, in Lean form -/

/-- **The entry** (not trusted: the correspondence row's first claim,
pending Kim's ruling, carried as a hypothesis): the entry cut well
formed, its spends meeting `CountReplay`'s entry premise. -/
def EntryOK : Prop :=
  r.history.entry.WF ∧ EntrySpend r.history.entry

/-- **The prefix of the first `k` blocks** (not trusted): the witness and
every attribution kept, the history's first `k` blocks, a modification
sited in a dropped block sited after the last cut. -/
def restrict (k : Nat) : SelectedRun :=
  { r with
    history := ⟨r.history.entry, r.history.blocks.take k⟩
    site := fun o i => match r.site o i with
      | .block j => if j < k then .block j else .after
      | e => e }

/-- **Each block's replay from a valid prefix** (not trusted: the
correspondence row's second claim, pending Kim's ruling, carried as a
hypothesis): from a count replay of the `k`-block prefix whose landings,
and block `k`'s, are in band, block `k`'s motion replays its pre-cut to
its post-cut, which is well formed. -/
def LocalReplay : Prop :=
  ∀ (k : Nat) (x : Snapshot) (b : Block), r.history.cuts[k]? = some x → r.history.blocks[k]? = some b →
    CountReplay (r.restrict k).history → LandingInBand (r.restrict (k + 1)).history →
    b.motion.replay x b.post ∧ b.post.WF

/-- **A block's ticket event** (not trusted): its actor and program
position, a check's at its opening (its record at the post-cut), a
landing's at its landing (its record at the pre-cut). -/
def EventAt (j : Nat) (α : ActorId) (p : Nat) : Prop :=
  ∃ b, r.history.blocks[j]? = some b ∧
    ((∃ t c, b.motion = .opens t ∧ r.CheckAt (j + 1) t c ∧ c.actor = α ∧ c.check = p) ∨
     (∃ t c i, b.motion = .lands t ∧ r.CheckAt j t c ∧ c.actor = α ∧ c.land = some (p, i)))

/-- **The properties `EventsOK` does not check** (not trusted: the
correspondence row's conditions 10-14, 16 and 17, pending Kim's ruling,
carried as a hypothesis; condition 15, allocation spans, needs lifetime
endpoints a selected run does not record). -/
structure Faithful (C : Context) (r : SelectedRun) : Prop where
  /-- Condition 10: an actor's ticket events in successive blocks are
  strictly ordered by program position. -/
  programOrder : ∀ (j j' : Nat) (α : ActorId) (p p' : Nat), r.EventAt j α p → r.EventAt j' α p' → j < j' → p < p'
  /-- Condition 11: an actor with a ticket open at a cut runs the next block
  only to land it. -/
  openRuns : ∀ (k : Nat) (t : Ticket) (c : CheckedAdd) (b : Block), r.OpenAt k t → r.CheckAt k t c → r.history.blocks[k]? = some b →
    r.actorAt k = c.actor → b.motion = .lands t
  /-- Condition 12: an environment block's actor is off the call's thread. -/
  envOffTid : ∀ (j : Nat) (b : Block), r.history.blocks[j]? = some b → b.call = none → (r.actorAt j).tid ≠ C.tid
  /-- Condition 13: a writer-tagged modification in a block is the RMW of
  the ticket the block lands, of the record's actor and landing position. -/
  writerLands : ∀ (o : Lifetime) (i : Nat) (m : Modification) (α : ActorId) (p j : Nat),
    (r.witness.mo o)[i]? = some m → m.writer = some (α, p) →
    r.site o i = .block j → ∃ b t c, r.history.blocks[j]? = some b ∧ b.motion = .lands t ∧
      r.CheckAt j t c ∧ c.target = o ∧ c.actor = α ∧ c.land = some (p, i)
  /-- Condition 14: every listed modification fits `m_rc`. -/
  rcRange : ∀ (o : Lifetime) (i : Nat) (m : Modification), (r.witness.mo o)[i]? = some m →
    RcRange m.rc
  /-- Condition 16: every block site of every lifetime is a block of the
  history. -/
  blockSites : ∀ (o : Lifetime) (i j : Nat), i < (r.witness.mo o).length → r.site o i = .block j →
    j < r.history.blocks.length
  /-- Condition 17: an opening's source is seen at its pre-cut. -/
  openingSeen : ∀ (j : Nat) (b : Block) (t : Ticket) (c : CheckedAdd), r.history.blocks[j]? = some b → b.motion = .opens t →
    r.CheckAt (j + 1) t c → (r.site c.target c.source).seen j
  /-- Condition 17: a landing's ticket is open at its pre-cut. -/
  landsOpen : ∀ (j : Nat) (b : Block) (t : Ticket), r.history.blocks[j]? = some b → b.motion = .lands t →
    ∃ x, r.history.cuts[j]? = some x ∧ t ∈ x.opened

/-- **The image's facts** (not trusted): `Replay`'s last four conjuncts,
copied; the bridge is `replay_iff_image`. The correspondence row's third
claim, pending Kim's ruling, is these facts given the band,
`LandingInBand r.history → r.ImageFacts C W s tr`, carried as a
hypothesis (`replay_of_image`). -/
def ImageFacts (C : Context) (W : List Nat) (s : RunState) (tr : List RunStep) : Prop :=
  r.history.blocks.length = tr.length ∧ GRunS.EntryOK W s ∧
  (∀ (k : Nat) (x : Snapshot), r.history.cuts[k]? = some x → x.matches (RunStep.last s (tr.take k)).g) ∧
  ∀ (k : Nat) (x : Snapshot) (b : Block) (st : RunStep), r.history.cuts[k]? = some x →
    r.history.blocks[k]? = some b → tr[k]? = some st →
    let pre := RunStep.last s (tr.take k)
    let liveW := GRunS.endW W s (tr.take k)
    st.own = b.call.isSome ∧
    match b.call with
    | some l => CallImage C liveW x pre st b.motion l
    | none => EnvImage C liveW pre st b.motion

/-! ## The bridges -/

variable {r} {C : Context}

/-- The run's landed actors are its match's. -/
theorem ticketMatch_landedActors (hc : CountReplay r.history) (ok : EventsOK C r) (k a : Nat) :
    (r.ticketMatch C hc ok).landedActors k a = r.landedActors k a :=
  rfl

/-- The run's open actors are its match's. -/
theorem ticketMatch_openActorsAt (hc : CountReplay r.history) (ok : EventsOK C r) (k : Nat)
    (x : Snapshot) (a : Nat) : (r.ticketMatch C hc ok).openActorsAt k x a = r.openActorsAt k x a :=
  rfl

/-- The run's charge is its match's. -/
theorem ticketMatch_charge (hc : CountReplay r.history) (ok : EventsOK C r) (p : WorkloadCredits)
    (k : Nat) (x : Snapshot) (a : Nat) : (r.ticketMatch C hc ok).charge p k x a = r.charge p k x a :=
  rfl

/-- The run's size is its match's. -/
theorem ticketMatch_sized (hc : CountReplay r.history) (ok : EventsOK C r) (p : WorkloadCredits) :
    (r.ticketMatch C hc ok).Sized p ↔ r.Sized p :=
  Iff.rfl

/-- The run's entry fit is its match's. -/
theorem ticketMatch_entryFits (hc : CountReplay r.history) (ok : EventsOK C r) (p : WorkloadCredits) :
    (r.ticketMatch C hc ok).EntryFits p ↔ r.EntryFits p :=
  Iff.rfl

/-- A replay is a count replay with the image's facts. -/
theorem replay_iff_image {W : List Nat} {s : RunState} {tr : List RunStep} :
    Replay C r.history W s tr ↔ CountReplay r.history ∧ r.ImageFacts C W s tr :=
  Iff.rfl

/-! ## The prefix restriction -/

section Restrict

variable {k : Nat}

theorem restrict_history : (r.restrict k).history = ⟨r.history.entry, r.history.blocks.take k⟩ := rfl

theorem restrict_cuts {j : Nat} (hj : j ≤ k) : (r.restrict k).history.cuts[j]? = r.history.cuts[j]? := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [History.cuts_getElem_succ, History.cuts_getElem_succ, restrict_history]
    simp only [List.getElem?_take]
    rw [ite_eq_left (by omega)]

theorem restrict_cuts_le {j : Nat} {x : Snapshot} (hx : (r.restrict k).history.cuts[j]? = some x) :
    j ≤ k := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    rw [History.cuts_getElem_succ, restrict_history] at hx
    simp only [List.getElem?_take] at hx
    by_cases h : j < k
    · omega
    · rw [ite_eq_right h] at hx; cases hx

theorem restrict_blocks {j : Nat} (hj : j < k) : (r.restrict k).history.blocks[j]? = r.history.blocks[j]? := by
  rw [restrict_history]
  simp only [List.getElem?_take]
  rw [ite_eq_left hj]

theorem restrict_blocks_lt {j : Nat} {b : Block} (hb : (r.restrict k).history.blocks[j]? = some b) :
    j < k ∧ r.history.blocks[j]? = some b := by
  rw [restrict_history] at hb
  simp only [List.getElem?_take] at hb
  by_cases h : j < k
  · rw [ite_eq_left h] at hb; exact ⟨h, hb⟩
  · rw [ite_eq_right h] at hb; cases hb

theorem restrict_seen {o : Lifetime} {i j : Nat} (hj : j ≤ k) :
    ((r.restrict k).site o i).seen j ↔ (r.site o i).seen j := by
  show (match r.site o i with
      | .block j' => if j' < k then EventSite.block j' else .after
      | e => e).seen j ↔ _
  cases r.site o i with
  | before => exact Iff.rfl
  | after => exact Iff.rfl
  | block j' =>
    by_cases h : j' < k
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, EventSite.seen, false_iff]
      omega

theorem restrict_site_block {o : Lifetime} {i j : Nat} (h : (r.restrict k).site o i = .block j) :
    r.site o i = .block j ∧ j < k := by
  revert h
  show (match r.site o i with
      | .block j' => if j' < k then EventSite.block j' else .after
      | e => e) = .block j → _
  cases r.site o i with
  | before => intro h; cases h
  | after => intro h; cases h
  | block j' =>
    by_cases hk : j' < k
    · simp only [hk, ↓reduceIte]
      intro h; cases h; exact ⟨rfl, hk⟩
    · simp only [hk, ↓reduceIte]; intro h; cases h

theorem restrict_site_of_lt {o : Lifetime} {i j : Nat} (h : r.site o i = .block j) (hj : j < k) :
    (r.restrict k).site o i = .block j := by
  show (match r.site o i with
      | .block j' => if j' < k then EventSite.block j' else .after
      | e => e) = _
  rw [h]
  simp only [hj, ↓reduceIte]

theorem restrict_liveAt {j a : Nat} {v : Cell} (h : (r.restrict k).LiveAt j a v) :
    j ≤ k ∧ r.LiveAt j a v := by
  obtain ⟨x, hx, hv⟩ := h
  have hj := restrict_cuts_le hx
  rw [restrict_cuts hj] at hx
  exact ⟨hj, x, hx, hv⟩

theorem restrict_openAt {j : Nat} {t : Ticket} (h : (r.restrict k).OpenAt j t) :
    j ≤ k ∧ r.OpenAt j t := by
  obtain ⟨x, hx, ht⟩ := h
  have hj := restrict_cuts_le hx
  rw [restrict_cuts hj] at hx
  exact ⟨hj, x, hx, ht⟩

theorem restrict_oneWriteIn {o : Lifetime} {j : Nat} (h : r.OneWriteIn o j) :
    (r.restrict k).OneWriteIn o j := fun i i' hi hi' hs hs' =>
  h i i' hi hi' (restrict_site_block hs).1 (restrict_site_block hs').1

theorem restrict_eventsOK (ok : EventsOK C r) : EventsOK C (r.restrict k) where
  coherent := ok.coherent
  oneOpen := ok.oneOpen
  current j a v hv := by
    obtain ⟨hj, hv'⟩ := restrict_liveAt hv
    obtain ⟨h1, h2⟩ := ok.current j a v hv'
    refine ⟨h1, fun i hi => ⟨(restrict_seen hj).trans (h2 i hi).1, fun j' hs => ?_⟩⟩
    obtain ⟨hs', hj'⟩ := restrict_site_block hs
    have := (h2 i hi).2 j' hs'
    rw [restrict_history]
    simp only [List.length_take]
    omega
  sameLife j a u v hu hv := ok.sameLife j a u v (restrict_liveAt hu).2 (restrict_liveAt hv).2
  freshLife j a v hv hgap := by
    obtain ⟨hj, hv'⟩ := restrict_liveAt hv
    obtain ⟨x, hx, hxa⟩ := hgap
    rw [restrict_cuts (by omega)] at hx
    obtain ⟨h1, h2⟩ := ok.freshLife j a v hv' ⟨x, hx, hxa⟩
    exact ⟨fun j' u hj' hu => h1 j' u hj' (restrict_liveAt hu).2,
      fun i hi0 hi hs => h2 i hi0 hi ((restrict_seen (by omega)).mp hs)⟩
  frozenBlock j a u v hu hv hfu hfv :=
    restrict_oneWriteIn (ok.frozenBlock j a u v (restrict_liveAt hu).2 (restrict_liveAt hv).2 hfu hfv)
  openTicket j t ht := by
    obtain ⟨hj, ht'⟩ := restrict_openAt ht
    obtain ⟨c, hc, htg, ham, hst, hcall, hsrc, hpos, hland⟩ := ok.openTicket j t ht'
    exact ⟨c, hc, htg, ham, hst, hcall, (restrict_seen hj).mpr hsrc, hpos,
      fun p i hl => ⟨(hland p i hl).1, fun hs => (hland p i hl).2 ((restrict_seen hj).mp hs)⟩⟩
  openInjective j t u ht hu := ok.openInjective j t u (restrict_openAt ht).2 (restrict_openAt hu).2
  keep j t ht ht' := ok.keep j t (restrict_openAt ht).2 (restrict_openAt ht').2
  ownActor j b hb := by
    obtain ⟨-, hb'⟩ := restrict_blocks_lt hb
    obtain ⟨h1, h2⟩ := ok.ownActor j b hb'
    exact ⟨h1, fun o i m α p hm hw hs => h2 o i m α p hm hw (restrict_site_block hs).1⟩
  opening j b t hb hm := ok.opening j b t (restrict_blocks_lt hb).2 hm
  landing j b t hb hm := by
    obtain ⟨hj, hb'⟩ := restrict_blocks_lt hb
    obtain ⟨c, p, i, hc, htg, hact, hland, hsite, hone⟩ := ok.landing j b t hb' hm
    exact ⟨c, p, i, hc, htg, hact, hland, restrict_site_of_lt hsite hj, restrict_oneWriteIn hone⟩

theorem restrict_frozenAtCut {a j : Nat} (hj : j ≤ k) :
    frozenAtCut (r.restrict k).history a j = frozenAtCut r.history a j := by
  unfold frozenAtCut
  rw [restrict_cuts hj]

theorem restrict_stretchStart {a : Nat} : ∀ {j : Nat}, j ≤ k →
    stretchStart (r.restrict k).history a j = stretchStart r.history a j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [stretchStart]
    rw [restrict_frozenAtCut (r := r) (a := a) (Nat.le_of_succ_le hj),
      restrict_stretchStart (Nat.le_of_succ_le hj)]

theorem restrict_landsOn {a j : Nat} (hj : j < k) :
    landsOn (r.restrict k).history a j = landsOn r.history a j := by
  unfold landsOn
  rw [restrict_blocks hj]

theorem restrict_landedBlocks {a j : Nat} (hj : j ≤ k) :
    landedBlocks (r.restrict k).history a j = landedBlocks r.history a j := by
  unfold landedBlocks
  rw [restrict_frozenAtCut hj, restrict_stretchStart hj]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [restrict_landsOn (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hj)]

theorem restrict_landTicket {j : Nat} (hj : j < k) :
    (r.restrict k).history.landTicket j = r.history.landTicket j := by
  unfold History.landTicket
  rw [restrict_blocks hj]

private theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem restrict_landedActors {a j : Nat} (hj : j ≤ k) :
    (r.restrict k).landedActors j a = r.landedActors j a := by
  unfold landedActors
  rw [restrict_landedBlocks hj]
  apply filterMap_congr'
  intro i hi
  have hi' : i < j := by
    unfold landedBlocks at hi
    split at hi
    · exact List.mem_range.mp (List.mem_filter.mp hi).1
    · cases hi
  rw [restrict_landTicket (Nat.lt_of_lt_of_le hi' hj)]
  rfl

theorem restrict_charge (p : WorkloadCredits) {j : Nat} (x : Snapshot) (a : Nat) (hj : j ≤ k) :
    (r.restrict k).charge p j x a = r.charge p j x a := by
  unfold charge
  rw [restrict_frozenAtCut hj, restrict_stretchStart hj, restrict_landedActors hj]
  rfl

theorem restrict_sized (p : WorkloadCredits) (hs : r.Sized p) : (r.restrict k).Sized p := by
  intro j x a v hx hv
  have hj := restrict_cuts_le hx
  rw [restrict_charge p x a hj]
  rw [restrict_cuts hj] at hx
  exact hs j x a v hx hv

theorem restrict_entryFits (p : WorkloadCredits) (k : Nat) : r.EntryFits p ↔ (r.restrict k).EntryFits p :=
  Iff.rfl

theorem restrict_length : (r.restrict r.history.blocks.length).history = r.history := by
  rw [restrict_history, List.take_length]

end Restrict

/-! ## The per-prefix count replay -/

/-- A count replay's entry is well formed and meets the entry premise. -/
theorem entryOK_of_countReplay (hc : CountReplay r.history) : r.EntryOK :=
  ⟨hc.1 _ List.mem_cons_self, hc.2.1⟩

/-- A count replay replays every block, from any prefix. -/
theorem localReplay_of_countReplay (hc : CountReplay r.history) : r.LocalReplay :=
  fun _ _ _ hx hb _ _ => ⟨hc.2.2 _ _ _ hx hb, hc.1 _ (List.mem_of_getElem? (History.post_cut hb))⟩


/-- **The band, one block on**: the `k`-block prefix's landings in band,
and block `k`'s. -/
theorem landingInBand_succ {k : Nat} (hb : LandingInBand (r.restrict k).history)
    (hk : ∀ x b t v, r.history.cuts[k]? = some x → r.history.blocks[k]? = some b → b.motion = .lands t →
      x.live t.target = some v → Layout.rcStuckSt < v.rc - (t.amount : Int)) :
    LandingInBand (r.restrict (k + 1)).history := by
  intro j x b t v hx hbj hm hv
  obtain ⟨hj, hbj'⟩ := restrict_blocks_lt hbj
  rw [restrict_cuts (by omega)] at hx
  by_cases hjk : j < k
  · rw [← restrict_cuts (k := k) (by omega)] at hx
    rw [← restrict_blocks (k := k) hjk] at hbj'
    exact hb j x b t v hx hbj' hm hv
  · obtain rfl : j = k := by omega
    exact hk x b t v hx hbj' hm hv

/-- The empty prefix is a count replay, from the entry. -/
theorem countReplay_restrict_zero (he : r.EntryOK) : CountReplay (r.restrict 0).history := by
  refine ⟨fun x hx => ?_, he.2, fun j x b _ hb => ?_⟩
  · rw [restrict_history] at hx
    simp only [History.cuts, List.take_zero, List.map_nil, List.mem_singleton] at hx
    subst hx; exact he.1
  · exact absurd (restrict_blocks_lt hb).1 (Nat.not_lt_zero _)

/-- **A count replay, one block on**: from a count replay of the `k`-block
prefix, its budget puts block `k`'s landing in band, and block `k`'s local
replay extends it. -/
theorem countReplay_restrict_succ (ok : EventsOK C r) (hf : r.Faithful C) (hl : r.LocalReplay)
    (p : WorkloadCredits) (hE : r.EntryFits p) (hS : r.Sized p) {k : Nat}
    (hk : k < r.history.blocks.length) (hc : CountReplay (r.restrict k).history) :
    CountReplay (r.restrict (k + 1)).history := by
  have ok' := restrict_eventsOK (k := k) ok
  have hw : ∀ t : Ticket, t.WF → t.amount ≤ literalWeight t := fun _ ht => literalWeight_ge ht
  have hbud : EpisodeBudget literalWeight (r.restrict k).history :=
    episodeBudget_of_sized hc ((r.restrict k).ticketMatch C hc ok') ok'.coherent ok'.oneOpen p
      ((ticketMatch_entryFits hc ok' p).mpr ((restrict_entryFits p k).mp hE))
      ((ticketMatch_sized hc ok' p).mpr (restrict_sized p hS))
  have hband : LandingInBand (r.restrict (k + 1)).history := by
    refine landingInBand_succ (landingInBand_of_budget hc hw hbud) fun x b t v hx hb hm hv => ?_
    obtain ⟨x', hx', ht⟩ := hf.landsOpen k b t hb hm
    rw [hx] at hx'; cases hx'
    have hxm : x ∈ (r.restrict k).history.cuts := by
      rw [← restrict_cuts (k := k) (Nat.le_refl _)] at hx
      exact List.mem_of_getElem? hx
    exact (landingGuardAt hc hw hbud hxm ht hv).1
  obtain ⟨b, hb⟩ : ∃ b, r.history.blocks[k]? = some b :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨x, hx⟩ : ∃ x, r.history.cuts[k]? = some x := by
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k =>
      rw [History.cuts_getElem_succ]
      exact ⟨_, by rw [List.getElem?_eq_getElem (by omega)]; rfl⟩
  obtain ⟨hrep, hwf⟩ := hl k x b hx hb hc hband
  refine ⟨fun y hy => ?_, hc.2.1, fun j y b' hy hb' => ?_⟩
  · obtain ⟨j, hj⟩ := History.mem_cuts hy
    have hjk := restrict_cuts_le hj
    by_cases h : j ≤ k
    · rw [restrict_cuts hjk, ← restrict_cuts (k := k) h] at hj
      exact hc.1 y (List.mem_of_getElem? hj)
    · obtain rfl : j = k + 1 := by omega
      rw [restrict_cuts hjk, History.post_cut hb] at hj
      cases hj; exact hwf
  · obtain ⟨hj, hb''⟩ := restrict_blocks_lt hb'
    rw [restrict_cuts (by omega)] at hy
    by_cases h : j < k
    · rw [← restrict_cuts (k := k) (by omega)] at hy
      rw [← restrict_blocks (k := k) h] at hb''
      exact hc.2.2 j y b' hy hb''
    · obtain rfl : j = k := by omega
      rw [hx] at hy; cases hy
      rw [hb] at hb''; cases hb''
      exact hrep

/-- **The per-prefix count replay**: every prefix of a valid (`EventsOK`,
`Faithful`) run is a count replay, given its entry (`EntryOK`: the entry
cut well formed and its spends meeting `CountReplay`'s entry premise), its
local replays (`LocalReplay`) and its workload's size (`EntryFits`,
`Sized`). -/
theorem countReplay_restrict (ok : EventsOK C r) (hf : r.Faithful C)
    (he : r.EntryOK) (hl : r.LocalReplay) (p : WorkloadCredits)
    (hE : r.EntryFits p) (hS : r.Sized p) {k : Nat} (hk : k ≤ r.history.blocks.length) :
    CountReplay (r.restrict k).history := by
  induction k with
  | zero => exact countReplay_restrict_zero he
  | succ k ih => exact countReplay_restrict_succ ok hf hl p hE hS hk (ih (Nat.le_of_succ_le hk))

/-- **The run's count replay and band**, derived. -/
theorem countReplay_landingInBand (ok : EventsOK C r) (hf : r.Faithful C)
    (he : r.EntryOK) (hl : r.LocalReplay) (p : WorkloadCredits)
    (hE : r.EntryFits p) (hS : r.Sized p) :
    CountReplay r.history ∧ LandingInBand r.history := by
  have hc : CountReplay r.history := by
    have := countReplay_restrict ok hf he hl p hE hS (Nat.le_refl r.history.blocks.length)
    rwa [restrict_length] at this
  have hw : ∀ t : Ticket, t.WF → t.amount ≤ literalWeight t := fun _ ht => literalWeight_ge ht
  refine ⟨hc, landingInBand_of_budget hc hw ?_⟩
  exact episodeBudget_of_sized hc (r.ticketMatch C hc ok) ok.coherent ok.oneOpen p
    ((ticketMatch_entryFits hc ok p).mpr hE) ((ticketMatch_sized hc ok p).mpr hS)

/-- **The run's replay**, from the image's facts at the derived band. -/
theorem replay_of_image (ok : EventsOK C r) (hf : r.Faithful C)
    (he : r.EntryOK) (hl : r.LocalReplay) (p : WorkloadCredits)
    (hE : r.EntryFits p) (hS : r.Sized p) {W : List Nat} {s : RunState} {tr : List RunStep}
    (hi : LandingInBand r.history → r.ImageFacts C W s tr) :
    Replay C r.history W s tr ∧ LandingInBand r.history :=
  let h := countReplay_landingInBand ok hf he hl p hE hS
  ⟨replay_iff_image.mpr ⟨h.1, hi h.2⟩, h.2⟩

end SelectedRun

end EpisodeReplay
end LeanObjectModel
