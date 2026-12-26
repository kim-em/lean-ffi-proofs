/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.EpisodeReplay

/-!
# Tests: a replay's call checks read from the witness (REPLAY-READS)

- **The race matched** (`race_match`): `EpisodeReplay`'s race replay
  (`race_replay`) and a witness of it (`wRace`: the box's modifications
  `LEAN_RC_STICKY + 1`, thread 1's landing to `LEAN_RC_STICKY`, the call's
  to `LEAN_RC_STICKY - 1`; `Coherent` and `oneOpenCheck`, `wRace_coherent`,
  `wRace_one`). The call's check read `LEAN_RC_STICKY + 1`, the first
  modification, while its landing's predecessor is `LEAN_RC_STICKY`
  (`race_reads`).
- **A check open at entry** (`suffix_replay`, `suffix_match`): the race
  from the cut after both tests; the call's landing matched, its check
  before the history (`suffix_lands`).
- **A check open at the end** (`prefix_replay`, `prefix_match`): the
  race up to the cut after both tests; the call's check matched, its
  landing after every later cut's modification (`prefix_open`).
- **An observation no write made** (`obs_replay`, `obs_no_match`): the
  race with the call's check observing `LEAN_RC_STICKY + 2`, still a
  replay, has no match to the race's witness: no modification of the box
  wrote it.
- **Two landings in one frozen stretch** (`replay₂`, `stretch_no_match`):
  the race extended by the call's second test at the frozen
  `LEAN_RC_STICKY - 1` (observing `LEAN_RC_STICKY + 1`) and its raw
  landing to `LEAN_RC_STICKY - 2`, still a replay; no coherent witness
  with one open check per actor has a match to it
  (`Replay.callLandings_frozen_stretch`).
- **A thaw inside a block** (`wThaw`, `thaw_no_match`): a coherent witness
  with one open check per actor, the box thawing between the call's two
  landings; it has no match: a match would put three writes in one block
  between two frozen counts, which `frozenWrites` excludes.
- **A whole drop's cascade** (`ReplayReadsCascade`): a block making two
  writes to one count between shared, unfrozen counts is admitted.
-/

namespace LeanObjectModelTests.ReplayReads

open LeanObjectModel LeanObjectModel.EpisodeReplay LeanObjectModelTests
open LeanObjectModel.ActorWitness
open LeanObjectModelTests.EpisodeReplay
open LeanObjectModelTests.StaleInc (S pInc)
open LeanObjectModelTests.TempRunS (Q hf r m₀ m₁ Rm R0 R1 R2 R2a R3 gc gc_extent checkR envC1 envT1 checkT1
  landT1 own_checkR access)
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check)
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw apart_Vw setRc_Vw lw)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The race's witness -/

def o40 : Lifetime := ⟨0x40, 0⟩
def o100 : Lifetime := ⟨0x100, 0⟩

def call : ActorId := ⟨0, 0⟩
def thread1 : ActorId := ⟨1, 0⟩

/-- The box's modifications: its count at the start, thread 1's landing,
the call's landing. -/
def mo40 : List Modification :=
  [⟨S + 1, none⟩, ⟨S, some (thread1, 1)⟩, ⟨S - 1, some (call, 1)⟩]

/-- The call's checked add: its test read the first modification, its
landing the third. -/
def cCall : CheckedAdd := ⟨call, o40, 1, 0, 0, some (1, 2)⟩
/-- Thread 1's: its test read the first, its landing the second. -/
def cT1 : CheckedAdd := ⟨thread1, o40, 1, 0, 0, some (1, 1)⟩

def wRace : C11Witness :=
  ⟨fun o => if o = o40 then mo40 else if o = o100 then [⟨0, none⟩] else [], [cCall, cT1]⟩

theorem mo_o40 : wRace.mo o40 = mo40 := rfl
theorem mo_o100 : wRace.mo o100 = [⟨0, none⟩] := rfl

theorem life_40 : (⟨0x40, 0⟩ : Lifetime) = o40 := rfl

theorem wRace_coherent : Coherent wRace := by
  intro c hc
  simp only [wRace, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨by decide, by decide, ⟨_, rfl, by decide⟩, fun k w p _ _ hp => absurd hp (Nat.not_lt_zero _),
      fun p k hl => ?_⟩
    cases hl
    exact ⟨by decide, by decide, _, _, rfl, rfl, rfl, by decide⟩
  · refine ⟨by decide, by decide, ⟨_, rfl, by decide⟩, fun k w p _ _ hp => absurd hp (Nat.not_lt_zero _),
      fun p k hl => ?_⟩
    cases hl
    exact ⟨by decide, by decide, _, _, rfl, rfl, rfl, by decide⟩

open Classical in
theorem wRace_one : oneOpenCheck wRace := by
  intro a p
  simp only [wRace, List.filter_cons, List.filter_nil]
  by_cases h0 : cCall.actor = a
  · have h1 : ¬ cT1.actor = a := by rw [← h0]; decide
    have : decide (cT1.actor = a ∧ cT1.check ≤ p ∧ ∀ q k, cT1.land = some (q, k) → p ≤ q) = false :=
      decide_eq_false fun h => h1 h.1
    rw [this]
    simp only [Bool.false_eq_true, ite_false]
    split <;> simp
  · have : decide (cCall.actor = a ∧ cCall.check ≤ p ∧ ∀ q k, cCall.land = some (q, k) → p ≤ q) = false :=
      decide_eq_false fun h => h0 h.1
    rw [this]
    simp only [Bool.false_eq_true, ite_false]
    split <;> simp

/-- Every modification the witness has of any lifetime. -/
theorem wRace_rc {o : Lifetime} {m : Modification} (hm : m ∈ wRace.mo o) :
    m.rc = S + 1 ∨ m.rc = S ∨ m.rc = S - 1 ∨ m.rc = 0 := by
  simp only [wRace] at hm
  split at hm
  · simp only [mo40, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp
  · split at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; simp
    · cases hm

/-! ## The race matched -/

/-- The box's current modification at each cut of the race. -/
def modRace (k : Nat) : Nat := if k ≤ 2 then 0 else if k = 3 then 1 else 2

/-- The cuts' counts as modifications: every live address's lifetime its
first, the box's current one `modOf k`, the constructor's its only one. -/
theorem cut_of {h : History} {modOf : Nat → Nat}
    (hcut : ∀ k x, h.cuts[k]? = some x → ∃ rc sp l, x = ⟨cells rc sp, l⟩ ∧
      ∃ m, mo40[modOf k]? = some m ∧ m.rc = rc) :
    ∀ (k : Nat) (x : Snapshot) (a : Nat) (v : Cell), h.cuts[k]? = some x → x.live a = some v →
      ∃ m, (wRace.mo ⟨a, 0⟩)[if a = 0x40 then modOf k else 0]? = some m ∧ m.rc = v.rc := by
  intro k x a v hx hv
  obtain ⟨rc, sp, l, rfl, m, hm, hmr⟩ := hcut k x hx
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨m, by rw [life_40, mo_o40]; exact hm, hmr⟩
  · exact ⟨⟨0, none⟩, rfl, rfl⟩

theorem cuts_hist : ∀ (k : Nat) (x : Snapshot), hist.cuts[k]? = some x → ∃ rc sp l, x = ⟨cells rc sp, l⟩ ∧
    ∃ m, mo40[modRace k]? = some m ∧ m.rc = rc := by
  intro k x hx
  rcases k with _ | _ | _ | _ | _ | k
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · simp [hist, History.cuts] at hx

theorem modRace_mono (k : Nat) : modRace k ≤ modRace (k + 1) := by
  unfold modRace; split <;> split <;> (try split) <;> (try split) <;> omega

theorem modRace_step (k : Nat) : modRace (k + 1) ≤ modRace k + 1 := by
  unfold modRace; split <;> split <;> (try split) <;> (try split) <;> omega

def race_match : CallWitnessMatch C hist wRace where
  incarnation := 0
  birth _ _ := 0
  modAt k a := if a = 0x40 then modRace k else 0
  record _ := 0
  cut := cut_of cuts_hist
  sameLife _ _ _ _ _ _ _ _ _ _ := rfl
  modMono k _ _ a _ _ _ _ _ _ := by
    show (if a = 0x40 then modRace k else 0) ≤ (if a = 0x40 then modRace (k + 1) else 0)
    split
    · exact modRace_mono k
    · exact Nat.le_refl _
  frozenWrites k _ _ a _ _ _ _ _ _ _ _ := by
    show (if a = 0x40 then modRace (k + 1) else 0) ≤ (if a = 0x40 then modRace k else 0) + 1
    split
    · exact modRace_step k
    · exact Nat.le_succ _
  check j b r t hb hl hm := by
    rcases j with _ | _ | _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl; cases hm
      exact ⟨cCall, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [hist] at hb
  land l b t hb hl hm := by
    rcases l with _ | _ | _ | _ | l
    · cases hb; cases hl
    · cases hb; cases hl
    · cases hb; cases hl
    · cases hb; cases hm
      exact ⟨cCall, 1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [hist] at hb
  pair _ _ _ _ _ _ _ _ _ _ _ := rfl
  exitOpen j b r t c p m hb hl hm hlast := by
    rcases j with _ | _ | _ | _ | j
    · cases hb; cases hl
    · exact absurd (hlast 3 _ (by decide) rfl) (by simp)
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [hist] at hb

/-- **The call's check read the first modification, before both
landings**: `LEAN_RC_STICKY + 1`, while its landing's predecessor is
`LEAN_RC_STICKY`, the RMW the third modification. -/
theorem race_reads :
    (∃ (c : CheckedAdd) (src : Modification), wRace.checks[race_match.record 1]? = some c ∧
      (wRace.mo c.target)[c.source]? = some src ∧ src.rc = S + 1 ∧ c.source = 0) ∧
    ∃ (c : CheckedAdd) (p : Nat) (before after : Modification),
      wRace.checks[race_match.record 3]? = some c ∧ c.land = some (p, 2) ∧
      (wRace.mo c.target)[1]? = some before ∧ before.rc = S ∧
      (wRace.mo c.target)[2]? = some after ∧ after.rc = S - 1 ∧
      after.writer = some (call, p) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, c, src, -, -, hc, -, -, -, -, hs, hrc, -⟩ :=
      race_replay.callCheckReadsFrom race_match wRace_coherent (j := 1) rfl rfl
    cases hc
    exact ⟨cCall, src, rfl, hs, hrc, rfl⟩
  · obtain ⟨t, x, u, v, c, p, before, after, hm, -, hx, hu, hv, hc, -, -, -, -, hland, -,
        hb, hbr, ha, har, hw, -⟩ := race_replay.callLandWritesFrom race_match wRace_coherent (l := 3) rfl rfl
    cases hm; cases hx; cases hc
    cases hu; cases hv
    exact ⟨cCall, p, before, after, rfl, hland, hb, hbr, ha, har, hw⟩

/-! ## A check open at entry: the race from the cut after both tests -/

def histS : History := ⟨x2, [⟨.lands t1, none, x3⟩, ⟨.lands t0, some .land, x4⟩]⟩

def trS : List RunStep := tr.drop 2

theorem suffix_count : CountReplay histS := by
  refine ⟨fun x hx => ?_, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · exact hist_wf x (by
      simp only [histS, hist, History.cuts, List.map, List.mem_cons] at hx ⊢
      rcases hx with h | h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact absurd h List.not_mem_nil)
  · rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => absurd h not_frozen_S1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h not_frozen_0, fun _ => rfl⟩
  · rcases k with _ | _ | k
    · cases hx; cases hb; exact replay_b2
    · cases hx; cases hb; exact replay_b3
    · simp [histS] at hb

theorem suffix_replay : Replay C histS [] (r R1 m₀) trS := by
  refine ⟨suffix_count, rfl, GRunS.entryOK_nil _, fun k x hx => ?_, fun k x b st hx hb hst => ?_⟩
  · rcases k with _ | _ | _ | k
    · cases hx; exact match_cells rfl rfl (by decide)
    · cases hx; exact match_cells rfl rfl (by decide)
    · cases hx; exact match_cells rfl rfl (by decide)
    · simp [histS, History.cuts] at hx
  · rcases k with _ | _ | k
    · cases hx; cases hb; cases hst
      exact ⟨rfl, envT1, ⟨fun h => by simp [Ticket.ofCall, t1, C] at h, Ticket.not_ofCallGet rfl⟩, .inl ⟨rfl, rfl, landT1⟩⟩
    · cases hx; cases hb; cases hst
      refine ⟨rfl, ⟨fun t ht _ => ⟨t0, rfl, ?_⟩, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl,
        fun ⟨_, hw, _⟩ => by
          simp [trS, tr, RunStep.last, r, R2, R1, TempRunS.R1a, R0, Rm, GState.writers,
            PendingOp.writer?] at hw, rfl, rfl, rfl,
        GState.callIdle_nil rfl, rawR, rfl, access R2, rfl⟩
      simp only [x3, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; rfl
    · simp [histS] at hb

def modS (k : Nat) : Nat := k

theorem cuts_histS : ∀ (k : Nat) (x : Snapshot), histS.cuts[k]? = some x → ∃ rc sp l, x = ⟨cells rc sp, l⟩ ∧
    ∃ m, mo40[modS k]? = some m ∧ m.rc = rc := by
  intro k x hx
  rcases k with _ | _ | _ | k
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · simp [histS, History.cuts] at hx

def suffix_match : CallWitnessMatch C histS wRace where
  incarnation := 0
  birth _ _ := 0
  modAt k a := if a = 0x40 then modS k else 0
  record _ := 0
  cut := cut_of cuts_histS
  sameLife _ _ _ _ _ _ _ _ _ _ := rfl
  modMono k _ _ a _ _ _ _ _ _ := by
    show (if a = 0x40 then modS k else 0) ≤ (if a = 0x40 then modS (k + 1) else 0)
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  frozenWrites k _ _ a _ _ _ _ _ _ _ _ := by
    show (if a = 0x40 then modS (k + 1) else 0) ≤ (if a = 0x40 then modS k else 0) + 1
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ _
  check j b r t hb hl hm := by
    rcases j with _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histS] at hb
  land l b t hb hl hm := by
    rcases l with _ | _ | l
    · cases hb; cases hl
    · cases hb; cases hm
      exact ⟨cCall, 1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [histS] at hb
  pair _ _ _ _ _ _ _ _ _ _ _ := rfl
  exitOpen j b r t c p m hb hl := by
    rcases j with _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histS] at hb

/-- **The call's landing, its check before the history**: its record the
call's checked add, its test (at program position 0) before the landing
(1); the modifications the theorem names, at the pre-cut and post-cut,
thread 1's landing (`S`) and the call's own (`S - 1`), one decrement
apart. -/
theorem suffix_lands : ∃ (c : CheckedAdd) (p : Nat) (before after : Modification), wRace.checks[suffix_match.record 1]? = some c ∧
    c.land = some (p, 2) ∧ c.check < p ∧ c.source = 0 ∧
    before = ⟨S, some (thread1, 1)⟩ ∧ after = ⟨S - 1, some (call, 1)⟩ ∧
    after.rc = wrap32 (before.rc - 1) := by
  obtain ⟨t, _, _, _, c, p, before, after, hm, -, -, -, -, hc, -, -, -, -, -, -,
      hbefore, -, hafter, -, -, hwrap⟩ :=
    suffix_replay.callLandWritesFrom suffix_match wRace_coherent (l := 1) rfl rfl
  cases hc
  cases hm
  change some ⟨S, some (thread1, 1)⟩ = some before at hbefore
  change some ⟨S - 1, some (call, 1)⟩ = some after at hafter
  exact ⟨cCall, 1, before, after, rfl, rfl, by decide, rfl, (Option.some.inj hbefore).symm,
    (Option.some.inj hafter).symm, hwrap⟩

/-! ## A check open at the end: the race up to the cut after both tests -/

def histP : History := ⟨x0, [⟨.opens t1, none, x1⟩, ⟨.opens t0, some (.check (S + 1)), x2⟩]⟩

def trP : List RunStep := tr.take 2

theorem prefix_count : CountReplay histP := by
  refine ⟨fun x hx => ?_, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · exact hist_wf x (by
      simp only [histP, hist, History.cuts, List.map, List.mem_cons] at hx ⊢
      rcases hx with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact absurd h List.not_mem_nil)
  · rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => absurd h not_frozen_S1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h not_frozen_0, fun _ => rfl⟩
  · rcases k with _ | _ | k
    · cases hx; cases hb; exact replay_open
    · cases hx; cases hb; exact replay_open
    · simp [histP] at hb

theorem prefix_replay : Replay C histP [] (r Rm m₀) trP := by
  refine ⟨prefix_count, rfl, GRunS.entryOK_nil _, fun k x hx => ?_, fun k x b st hx hb hst => ?_⟩
  · rcases k with _ | _ | _ | k
    · cases hx; exact match_cells rfl rfl (by decide)
    · cases hx; exact match_cells rfl rfl (by decide)
    · cases hx; exact match_cells rfl rfl (by decide)
    · simp [histP, History.cuts] at hx
  · rcases k with _ | _ | k
    · cases hx; cases hb; cases hst
      exact ⟨rfl, envC1, ⟨fun h => by simp [Ticket.ofCall, t1, C] at h, Ticket.not_ofCallGet rfl⟩, checkT1⟩
    · cases hx; cases hb; cases hst
      refine ⟨rfl, ⟨fun t ht ho => ?_, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl, fun ⟨_, hw, _⟩ => by
          simp [trP, tr, RunStep.last, r, R0, Rm, GState.writers, PendingOp.writer?] at hw,
        by decide, rfl, checkR, own_checkR⟩
      simp only [x1, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; cases ho
    · simp [histP] at hb

theorem cuts_histP : ∀ (k : Nat) (x : Snapshot), histP.cuts[k]? = some x → ∃ rc sp l, x = ⟨cells rc sp, l⟩ ∧
    ∃ m, mo40[(fun _ => 0) k]? = some m ∧ m.rc = rc := by
  intro k x hx
  rcases k with _ | _ | _ | k
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · cases hx; exact ⟨_, _, _, rfl, _, rfl, rfl⟩
  · simp [histP, History.cuts] at hx

def prefix_match : CallWitnessMatch C histP wRace where
  incarnation := 0
  birth _ _ := 0
  modAt _ _ := 0
  record _ := 0
  cut k x a v hx hv := by
    obtain ⟨m, hm, hmr⟩ := cut_of (modOf := fun _ => 0) cuts_histP k x a v hx hv
    exact ⟨m, by split at hm <;> exact hm, hmr⟩
  sameLife _ _ _ _ _ _ _ _ _ _ := rfl
  modMono _ _ _ _ _ _ _ _ _ _ := Nat.le_refl _
  frozenWrites _ _ _ _ _ _ _ _ _ _ _ _ := Nat.le_succ _
  check j b r t hb hl hm := by
    rcases j with _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl; cases hm
      exact ⟨cCall, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [histP] at hb
  land l b t hb hl hm := by
    rcases l with _ | _ | l
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histP] at hb
  pair j l bj bl _ hjl hbj hlj hbl hll _ := by
    rcases l with _ | _ | l
    · cases hbl; cases hll
    · cases hbl; cases hll
    · simp [histP] at hbl
  exitOpen j b r t c p m hb hl hm hlast hc hland k x v hjk hx hv _ := by
    rcases j with _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hm; cases hc; cases hland
      decide
    · simp [histP] at hb

/-- **The call's check, its landing after the history**: it read the
first modification, and lands, in the witness, on the third, after the
last cut's (the first). -/
theorem prefix_open : ∃ c src p m, wRace.checks[prefix_match.record 1]? = some c ∧
    (wRace.mo c.target)[c.source]? = some src ∧ src.rc = S + 1 ∧ c.land = some (p, m) ∧
    prefix_match.modAt 2 0x40 < m := by
  obtain ⟨t, c, src, hm, hc, hs, hrc, hopen⟩ :=
    prefix_replay.callCheckOpenAtExit prefix_match wRace_coherent (j := 1) rfl rfl
      (fun k bk hk hb => by
        rcases k with _ | _ | k
        · omega
        · omega
        · simp [histP] at hb)
  cases hm; cases hc
  exact ⟨cCall, src, 1, 2, rfl, hs, hrc, rfl, hopen 1 2 rfl 2 x2 _ (by decide) rfl rfl rfl⟩

/-! ## An observation no write made -/

/-- The race, the call's check observing `LEAN_RC_STICKY + 2`. -/
def histB : History :=
  ⟨x0, [⟨.opens t1, none, x1⟩, ⟨.opens t0, some (.check (S + 2)), x2⟩,
    ⟨.lands t1, none, x3⟩, ⟨.lands t0, some .land, x4⟩]⟩

theorem histB_cuts : histB.cuts = hist.cuts := rfl

theorem obs_count : CountReplay histB := by
  refine ⟨fun x hx => hist_wf x (by rwa [← histB_cuts]), hist_count.2.1, fun k x b hx hb => ?_⟩
  rcases k with _ | _ | _ | _ | k
  · cases hx; cases hb; exact replay_open
  · cases hx; cases hb; exact replay_open
  · cases hx; cases hb; exact replay_b2
  · cases hx; cases hb; exact replay_b3
  · simp [histB] at hb

/-- **Still a replay**: the observed count is constrained only to pass. -/
theorem obs_replay : Replay C histB [] (r Rm m₀) tr := by
  refine ⟨obs_count, rfl, GRunS.entryOK_nil _, fun k x hx => race_matches k x (by rwa [← histB_cuts]),
    fun k x b st hx hb hst => ?_⟩
  rcases k with _ | _ | _ | _ | k
  · cases hx; cases hb; cases hst
    exact ⟨rfl, envC1, ⟨fun h => by simp [Ticket.ofCall, t1, C] at h, Ticket.not_ofCallGet rfl⟩, checkT1⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht ho => ?_, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl, fun ⟨_, hw, _⟩ => by
        simp [tr, RunStep.last, r, R0, Rm, GState.writers, PendingOp.writer?] at hw,
      by decide, rfl, checkR, own_checkR⟩
    simp only [x1, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; cases ho
  · cases hx; cases hb; cases hst
    exact ⟨rfl, envT1, ⟨fun h => by simp [Ticket.ofCall, t1, C] at h, Ticket.not_ofCallGet rfl⟩, .inl ⟨rfl, rfl, landT1⟩⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht _ => ⟨t0, rfl, ?_⟩, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl,
      fun ⟨_, hw, _⟩ => by
        simp [tr, RunStep.last, r, R2, R1, TempRunS.R1a, R0, Rm, GState.writers, PendingOp.writer?] at hw,
      rfl, rfl, rfl, GState.callIdle_nil rfl, rawR, rfl, access R2, rfl⟩
    simp only [x3, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; rfl
  · simp [histB] at hb

/-- **No match to the race's witness**: the box's modifications wrote
`LEAN_RC_STICKY + 1`, `LEAN_RC_STICKY` and `LEAN_RC_STICKY - 1`, the
constructor's 0, none of them `LEAN_RC_STICKY + 2`. -/
theorem obs_no_match : ¬ Nonempty (CallWitnessMatch C histB wRace) := by
  rintro ⟨link⟩
  obtain ⟨c, src, -, -, -, -, hs, hrc⟩ := link.check 1 _ (S + 2) t0 rfl rfl rfl
  rcases wRace_rc (List.mem_of_getElem? hs) with h | h | h | h <;> rw [hrc] at h <;> revert h <;> decide


/-! ## The call landing twice in one frozen stretch: no match -/

/-- After the race, the call's second test, at the frozen count
`LEAN_RC_STICKY - 1`: its record in flight. -/
def R4 : GState := { R3 with pend := [.staleCheck 0 0x40] }

/-- Its increment as modelled at the frozen count: a skip. -/
def R4a : GState :=
  ⟨Vw (S - 1) gc, setRcBytes R4.rd (S - 1), heldOf [(0x40, 4)], R4.L ++ [.skippedInc 0x40], [], [], [], [],
    [], R4.pend⟩

/-- After its landing: `LEAN_RC_STICKY - 2`, no record in flight. -/
def R5 : GState :=
  ⟨Vw (S - 2) gc, setRcBytes R4a.rd (S - 2), heldOf [(0x40, 4)], R4.L, [], [], [], [], [], []⟩

def m₂ : Nat → Nat := fun q => m₁ q + pInc q

theorem rr_S2 : RcRange (S - 2) := by unfold RcRange; decide
theorem frozen_S2 : Frozen (S - 2) := ⟨by decide, by decide⟩

/-- The call's second passed test, of the box at the frozen count. -/
theorem check4 : PendStepX A (fun _ => 0) (fun _ => 0) R3 R4 :=
  .staleCheck (t := 0) (o := RelySteps.box (S - 1)) (by decide) List.not_mem_nil List.not_mem_nil rfl
    (countWord_Vw _ _ gc_extent rr_S1') (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem own_check4 {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Q Q 0 cw hf (fun _ => 0) (fun _ => 0) (r R3 m₁) (r R4 m₁) :=
  .check check4 rfl (.inl ⟨fun _ hw _ => by simp [GState.writers, r, R3] at hw,
    .root (.inl (by simp [r, m₁, m₀, pInc, heldOf]))⟩) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem held_inc3 (q : Nat) :
    heldOf [(0x40, 4)] q = heldOf [(0x40, 3)] q + pInc q - (fun _ => 0) q := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, pInc, e, beq_false_of_ne e]

theorem inv_R4a : R4a.Inv :=
  ⟨globalCount_of_check (l := lw (S - 1) gc) (hl := [(0x40, 4)]) (L := R4a.L) (by decide),
    fun _ h => by cases h⟩

theorem incR4 : IncRefN 0x40 1 R4.V R4.rd (.ok (R4a.V, R4a.rd)) :=
  ⟨RelySteps.box (S - 1), rfl, by
      show Vw (S - 1) gc = { Vw (S - 1) gc with
        heap := (Vw (S - 1) gc).heap.setRc 0x40 (incRefN (RelySteps.box (S - 1)).1.rc 1) }
      rw [show incRefN (RelySteps.box (S - 1)).1.rc 1 = S - 1 by decide, setRc_Vw],
    setRcBytes_writes _ _, by
      show BytesAt _ 0x40 (rcBytes (incRefN (RelySteps.box (S - 1)).1.rc 1))
      rw [show incRefN (RelySteps.box (S - 1)).1.rc 1 = S - 1 by decide]; exact setRcBytes_at _ _⟩

/-- The call's second increment, modelled at the frozen count: a skip. -/
theorem primR4 : EnvPrim A (fun _ => 0) pInc R4 R4a := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) R4 R4a.V R4a.rd
      (R4.L ++ List.replicate (incSkipped (RelySteps.box (S - 1)).1.rc 1) (.skippedInc 0x40)) :=
    .incRefN (o := RelySteps.box (S - 1)) List.not_mem_nil rfl rr_S1'
      (countWord_Vw (rd := R2a.rd) _ _ gc_extent rr_S1')
      (fun _ _ _ => apart_Vw _ _ gc_extent) (by decide) incR4
  rw [show R4.L ++ List.replicate (incSkipped (RelySteps.box (S - 1)).1.rc 1) (InFlight.skippedInc 0x40) =
    R4a.L by decide] at hp
  exact ⟨hp, funext held_inc3, rfl, inv_R4a, rfl, rfl, rfl, rfl, rfl⟩

/-- The call's second ticket. -/
def t2 : Ticket := ⟨2, 0x40, 1, .staleCheck 0 0x40, none⟩

theorem t2_wf : t2.WF := ⟨by decide, by decide, rfl⟩

/-- **The call's second landing, raw**: `LEAN_RC_STICKY - 1` to
`LEAN_RC_STICKY - 2`. -/
theorem rawR4 : RawLand A 0 t2 R4 R5 := by
  refine ⟨by decide, countWord_Vw _ _ gc_extent rr_S1', apart_Vw _ _ gc_extent, ?_, R4a, ?_, ?_⟩
  · refine ⟨RelySteps.box (S - 1), rfl, ?_, ?_, ?_⟩
    · show Vw (S - 2) gc =
        { Vw (S - 1) gc with heap := (Vw (S - 1) gc).heap.setRc 0x40 (wrap32 (S - 1 - 1)) }
      rw [show wrap32 (S - 1 - 1) = S - 2 by decide, setRc_Vw]; rfl
    · show WritesOnly R4.rd (setRcBytes (setRcBytes R4.rd (S - 1)) (S - 2)) 0x40 4
      rw [setRcBytes_twice]; exact setRcBytes_writes _ _
    · show BytesAt (setRcBytes (setRcBytes R4.rd (S - 1)) (S - 2)) 0x40 (rcBytes (wrap32 (S - 1 - 1)))
      rw [show wrap32 (S - 1 - 1) = S - 2 by decide]; exact setRcBytes_at _ _
  · exact primR4
  · rfl

def x5 : Snapshot := ⟨cells (S - 1) 2, [t2]⟩
def x6 : Snapshot := ⟨cells (S - 2) 3, []⟩

/-- **The race, the call testing and landing again at the frozen count**:
its second test observes `LEAN_RC_STICKY + 1` (constrained only to pass). -/
def hist₂ : History :=
  ⟨x0, hist.blocks ++ [⟨.opens t2, some (.check (S + 1)), x5⟩, ⟨.lands t2, some .land, x6⟩]⟩

def tr₂ : List RunStep := tr ++ [⟨true, fun _ => 0, fun _ => 0, r R4 m₁⟩, ⟨true, fun _ => 0, pInc, r R5 m₂⟩]

theorem hist₂_wf : ∀ x ∈ hist₂.cuts, x.WF := by
  intro x hx
  simp only [hist₂, hist, History.cuts, List.cons_append, List.nil_append, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hist_wf _ (by simp [hist, History.cuts])
  · exact hist_wf _ (by simp [hist, History.cuts])
  · exact hist_wf _ (by simp [hist, History.cuts])
  · exact hist_wf _ (by simp [hist, History.cuts])
  · exact hist_wf _ (by simp [hist, History.cuts])
  · exact snap_wf rr_S1' (frozen_shared frozen_S1) (by decide)
      fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨t2_wf, rfl⟩
  · exact snap_wf rr_S2 (frozen_shared frozen_S2) List.nodup_nil (fun _ h => absurd h List.not_mem_nil)

/-- Opening a ticket at the frozen count: the box's count and spend kept. -/
theorem replay_open_frozen {t : Ticket} {l : List Ticket} :
    (Move.opens t).replay ⟨cells (S - 1) 2, l⟩ ⟨cells (S - 1) 2, t :: l⟩ := by
  refine ⟨rfl, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    simp only [Move.amountAt, ite_true]
    refine ⟨⟨fun _ => .inr ⟨frozen_shared frozen_S1, Int.le_refl _⟩, fun _ h => absurd (frozen_shared frozen_S1) h⟩, ?_⟩
    rw [ite_eq_left frozen_S1, ite_eq_left frozen_S1]
  · exact replay_100 (rc := S - 1) (sp := 2) (l := l) _ rfl _ rfl

theorem replay_b5 : (Move.lands t2).replay x5 x6 := by
  refine ⟨⟨by simp [x5], by decide, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    have hn : (Move.lands t2).amountAt 0x40 = 1 := rfl
    simp only [hn]
    refine ⟨⟨frozen_shared frozen_S1, by decide⟩, ?_⟩
    rw [ite_eq_left frozen_S2, ite_eq_left frozen_S1]
  · exact replay_100 (rc := S - 1) (sp := 2) (l := [t2]) _ rfl _ rfl

theorem hist₂_count : CountReplay hist₂ := by
  refine ⟨hist₂_wf, hist_count.2.1, fun k x b hx hb => ?_⟩
  rcases k with _ | _ | _ | _ | _ | _ | k
  · cases hx; cases hb; exact replay_open
  · cases hx; cases hb; exact replay_open
  · cases hx; cases hb; exact replay_b2
  · cases hx; cases hb; exact replay_b3
  · cases hx; cases hb; exact replay_open_frozen
  · cases hx; cases hb; exact replay_b5
  · simp [hist₂, hist] at hb

theorem hist₂_matches : ∀ (k : Nat) (x : Snapshot), hist₂.cuts[k]? = some x →
    x.matches (RunStep.last (r Rm m₀) (tr₂.take k)).g := by
  intro k x hx
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · simp [hist₂, hist, History.cuts] at hx

theorem access₁ (g : GState) : CallAccessible hf (r g m₁) 0x40 :=
  .root (.inl (by simp [r, m₁, m₀, pInc, heldOf]))

/-- **Still a replay**: the model admits the second test at the frozen
count, its observation only required to pass, and the raw landing. -/
theorem replay₂ : Replay C hist₂ [] (r Rm m₀) tr₂ := by
  refine ⟨hist₂_count, rfl, GRunS.entryOK_nil _, hist₂_matches, fun k x b st hx hb hst => ?_⟩
  rcases k with _ | _ | _ | _ | _ | _ | k
  · cases hx; cases hb; cases hst
    exact ⟨rfl, envC1, ⟨fun h => by simp [Ticket.ofCall, t1, C] at h, Ticket.not_ofCallGet rfl⟩, checkT1⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht ho => ?_, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl, fun ⟨_, hw, _⟩ => by
        simp [tr₂, tr, RunStep.last, r, R0, Rm, GState.writers, PendingOp.writer?] at hw,
      by decide, rfl, checkR, own_checkR⟩
    simp only [x1, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; cases ho
  · cases hx; cases hb; cases hst
    exact ⟨rfl, envT1, ⟨fun h => by simp [Ticket.ofCall, t1, C] at h, Ticket.not_ofCallGet rfl⟩, .inl ⟨rfl, rfl, landT1⟩⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht _ => ⟨t0, rfl, ?_⟩, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl,
      fun ⟨_, hw, _⟩ => by
        simp [tr₂, tr, RunStep.last, r, R2, R1, TempRunS.R1a, R0, Rm, GState.writers,
          PendingOp.writer?] at hw,
      rfl, rfl, rfl, GState.callIdle_nil rfl, rawR, rfl, access R2, rfl⟩
    simp only [x3, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; rfl
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht _ => absurd ht List.not_mem_nil, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl, fun ⟨_, hw, _⟩ => by
        simp [tr₂, tr, RunStep.last, r, R3, GState.writers] at hw,
      by decide, rfl, check4, own_check4⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht _ => ⟨t2, rfl, ?_⟩, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl,
      fun ⟨_, hw, _⟩ => by
        simp [tr₂, tr, RunStep.last, r, R4, R3, GState.writers, PendingOp.writer?] at hw,
      rfl, rfl, rfl, GState.callIdle_nil rfl, rawR4, rfl, access₁ R4, rfl⟩
    simp only [x5, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; rfl
  · simp [hist₂, hist] at hb

/-- The box frozen at the cuts between the call's two landings. -/
theorem hist₂_frozen : FrozenCuts hist₂ 0x40 4 5 := by
  intro k h1 h2
  obtain rfl | rfl : k = 4 ∨ k = 5 := by omega
  · exact ⟨_, _, rfl, rfl, frozen_S1⟩
  · exact ⟨_, _, rfl, rfl, frozen_S1⟩

/-- **No witness matches**: whatever the witness, if it is coherent and
has one open check per actor, it has no match to this replay. The call
lands twice (blocks 3 and 5) on the box frozen at every cut between, so
`Replay.callLandings_frozen_stretch` refutes any match: the replay alone
admits what the witness's laws, through the match, exclude. -/
theorem stretch_no_match (w : C11Witness) (hc : Coherent w) (ho : oneOpenCheck w) :
    ¬ Nonempty (CallWitnessMatch C hist₂ w) := by
  rintro ⟨link⟩
  exact replay₂.callLandings_frozen_stretch link hc ho (l₁ := 3) (l₂ := 5) (a := 0x40)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hist₂_frozen

/-! ## A thaw inside a block: two writes, excluded -/

def cA : ActorId := call
def cB : ActorId := thread1

/-- Round b's witness: between the call's two landings (2 and 6), the box
thaws (4, at `LEAN_RC_STICKY + 1`), so the two landings are in different
episodes. -/
def moThaw : List Modification :=
  [⟨S + 1, none⟩, ⟨S, some (cB, 2)⟩, ⟨S - 1, some (cA, 2)⟩, ⟨S, none⟩, ⟨S + 1, none⟩,
    ⟨S - 1, some (cB, 4)⟩, ⟨S - 2, some (cA, 4)⟩]

def wThaw : C11Witness :=
  ⟨fun o => if o = o40 then moThaw else if o = o100 then [⟨0, none⟩] else [],
    [⟨cA, o40, 1, 1, 0, some (2, 2)⟩, ⟨cA, o40, 1, 3, 4, some (4, 6)⟩,
     ⟨cB, o40, 1, 1, 0, some (2, 1)⟩, ⟨cB, o40, 2, 3, 4, some (4, 5)⟩]⟩

theorem moThaw_eq : wThaw.mo o40 = moThaw := rfl

theorem wThaw_coherent : Coherent wThaw := by
  intro c hc
  simp only [wThaw, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, ⟨_, rfl, by decide⟩, fun k w p hk hw hp => ?_, fun p k hl => ?_⟩ <;>
    first
      | (cases hl; exact ⟨by decide, by decide, _, _, rfl, rfl, rfl, by decide⟩)
      | (rw [moThaw_eq] at hk
         rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
           simp only [moThaw, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
             Option.some.injEq, reduceCtorEq] at hk <;>
           (try subst hk) <;>
           simp_all [cA, cB, call, thread1] <;> omega)

open Classical in
theorem wThaw_one : oneOpenCheck wThaw := by
  intro a p
  simp only [wThaw, List.filter_cons, List.filter_nil, cA, cB, call, thread1]
  by_cases h1 : a = ⟨0, 0⟩
  · subst h1
    by_cases hp : p ≤ 2
    · simp [hp, show ¬ (3 ≤ p) by omega]; split <;> simp
    · simp [hp]; split <;> simp
  · by_cases h2 : a = ⟨1, 0⟩
    · subst h2
      by_cases hp : p ≤ 2
      · simp [hp, show ¬ (3 ≤ p) by omega]; split <;> simp
      · simp [hp]; split <;> simp
    · simp [Ne.symm h1, Ne.symm h2]

/-- **The thaw has no match either**: `wThaw` is coherent with one open
check per actor, its modifications agree with every cut's count, and the
call's two landings are records of the call's. A match would have to put
the thaw (3 and 4, and thread 1's landing, 5) inside block 4, the call's
second test, between two frozen counts: three writes, which
`frozenWrites` excludes (round b's (iv): with only the counts at the
cuts, the match would exist and the stretch would not be one episode). -/
theorem thaw_no_match : ¬ Nonempty (CallWitnessMatch C hist₂ wThaw) :=
  stretch_no_match wThaw wThaw_coherent wThaw_one

end LeanObjectModelTests.ReplayReads
