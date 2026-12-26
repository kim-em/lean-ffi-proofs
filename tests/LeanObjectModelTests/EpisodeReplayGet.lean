/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.EpisodeReplay
import LeanObjectModelTests.GetSplit

/-!
# Tests: the call's get in a replay, and the window guard (GETWIN-2)

- **The call's get replayed** (`get_replay`): the call's window open on a
  persistent ref `x` (`GetSplit`'s `g₁`), its get's test passing
  (`PendStepX.getCheck`, `.open` to `.checked`, labelled `getCheck`,
  opening the get's ticket) and its add landing (`PendStepX.getCommit`,
  `.checked` to `.incd`, labelled `getLand`), both the call's own get
  (`OwnGet`, the advance phase), the window open at every cut. The
  replay's landing is in band (`get_inBand`), so it yields the sequencing
  witness (`get_seq`, through `EpisodeReplay.seq`).
- **The call's get retires an increment in flight**
  (`count_le_S_needs_hi`, `nil_count_le_needs_hw`): from a state of the
  discipline (`discG₀`), the call's opening and test give `DisciplineS`
  at `σ₂` (`discG₂`), and its landing (`getCom`) retires the box's
  `incPending` entry, against main's `OwnStepS.count_le_S` and
  `OwnStepS.nil_count_le`.
- **Another thread does not open or land the call's get ticket**
  (`env_not_land_callGet`, `env_not_open_callGet`): `EnvImage` rejects
  both, the ticket's record on the ref the call's window names.
- **The get labels take only a get's checked increment**
  (`getLand_not_stale`, `getCheck_not_stale`): a stale check's ticket is
  rejected under either.
- **A stale-check landing at an open window is rejected**
  (`stale_land_open_post`, `stale_land_open_pre`): `TempRunS`'s race,
  the call's real landing (`R2` to `R3`), with the call's window open
  after it or before it: no label admits it (`WinGet`; between the get's
  exchanges the call runs only `inc(val)`), and it is no `OwnStepS` step
  (`not_own_land_open_post`, `not_own_land_open_pre`: the arms other than
  the get run with the window closed, `noWin`), the same landing at no
  window an own step (`TempRunS.own_landR`, `noWin` by `rfl`).
- **The image narrowed** (`wide_replayU`, `wide_not_replay`,
  `wide_not_seq`, `wide_not_seqOn`): the race with the last cut's window
  open (`trW`) satisfies the image without the guard (main's text,
  `ReplayU`) but not `Replay`, and has no `GRunS.Seq` witness, at any
  parameters, nor one of `GRunS.SeqOn`'s unrestricted instance.
- **Meaning unchanged at no window** (`callImage_iff_none`,
  `envImage_iff_none`, `replay_iff_none`): with the call's window closed
  at a step's two ends, `CallImage` and `EnvImage` are main's definitions
  with the guard removed (`CallImageU`, `EnvImageU`, test-local copies over
  the widened labels, the get labels' arms `False` as main's catch-all
  makes them), and with it closed at every cut of a run, `Replay` is
  `ReplayU`. The race at no window (`race_replayU`).
- **The call's get matched to a witness** (`get_base`, `get_match`,
  `get_other_no_match`): the replayed get has a `CallWitnessMatch` to a
  coherent witness (`wGet_coherent`) whoever's its checked add is, an
  extended match (`CallWitnessMatchGet`) when the add is the call's, and
  no extended match when it is another thread's: the extension's
  `getCheck` and `getLand` name the call's actor.
- **One checked add, the call's** (`two_records_no_pair`,
  `getLand_other_no_match`): the test and the landing at two distinct adds
  of the call's meet the base and the actor fields (`two_getCheck`,
  `two_getLand`) but not `getPair`; with the call's test never landed and
  the landed add thread 1's, `getLand` alone fails (`mix_getCheck`: the
  test's record can be the call's). Both witnesses meet `Coherent`, and
  `wTwo` `oneOpenCheck` (`wTwo_coherent`, `wTwo_one`, `wMix_coherent`):
  its second add is a later test, so the pairing is not the witness's own
  laws.
- **An unlanded get test** (`getE_match`, `getE_early_no_match`): with the
  call's test its last own step and another thread's block after it
  (`histGE`), a coherent witness whose call add lands after the last cut's
  modification matches (`wGE_coherent`), and `get_match`'s witness, whose
  add lands at that modification, does not (`getExitOpen`).
-/

namespace LeanObjectModelTests.EpisodeReplayGet

open LeanObjectModel LeanObjectModel.EpisodeReplay LeanObjectModelTests
open LeanObjectModel.ActorWitness (Shared Frozen)
open LeanObjectModelTests.EpisodeReplay
open LeanObjectModelTests.GetSplit (g₁ g₂ g₃ Vw lw gx0 gx0_extent countWord_Vw apart_Vw setRc_Vw
  held_g₂)
open LeanObjectModelTests.RelySteps (setRcBytes_writes setRcBytes_at)
open LeanObjectModelTests.StaleInc (pInc)
open LeanObjectModelTests.TempRunS (r m₀ m₁ Rm R0 R1 R2 R3 envC1 envT1 checkR landT1 checkT1
  own_checkR access)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The call's get, replayed -/

/-- The call, its own window on the persistent `x` at `0x100`. -/
def CG : Context := ⟨A, [], fun _ => False, fun _ => False, fun _ => False, fun _ => 0, 0⟩

/-- The get's checked increment of the box, the record on `x`. -/
def tg : Ticket := ⟨0, 0x40, 1, .refGet 0x100 0x40 .checked (.persistent []), none⟩

/-- The window open (`g₁`), the test passed (`g₂`), the add landed
(`g₃`), the call's window on `x` throughout. -/
def σ₁ : RunState := ⟨g₁, fun _ => 0, fun _ => False, fun _ => False, some 0x100⟩
def σ₂ : RunState := ⟨g₂, fun _ => 0, fun _ => False, fun _ => False, some 0x100⟩
def σ₃ : RunState := ⟨g₃, fun _ => 0, fun _ => False, fun _ => False, some 0x100⟩

theorem pend₁₂ : g₂.pend = g₁.pend.map fun op =>
    if op = .refGet 0x100 0x40 .open (.persistent []) then tg.record else op := by
  simp [g₁, g₂, tg]

theorem pend₂₃ : g₃.pend = g₂.pend.map fun op =>
    if op = tg.record then .refGet 0x100 0x40 .incd (.persistent []) else op := by
  simp [g₂, g₃, tg]

/-- **The get's test passes** (`PendStepX.getCheck`) at `-1`. -/
theorem chkX : PendStepX A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) g₁ g₂ :=
  .getCheck (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box (-1))
    (List.mem_singleton_self _) (by decide) List.not_mem_nil rfl
    (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide))
    (by decide) (by decide) rfl rfl (funext held_g₂) rfl rfl rfl rfl rfl rfl rfl

/-- **The get's add lands** (`PendStepX.getCommit`), from `-1` to `-2`. -/
theorem comX : PendStepX A (fun _ => 0) (fun _ => 0) g₂ g₃ :=
  .getCommit (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box (-1)) (L₀ := [])
    (List.mem_singleton_self _) (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx0_extent)
    ⟨RelySteps.box (-1), rfl, by
        show Vw (-2) gx0 = { Vw (-1) gx0 with
          heap := (Vw (-1) gx0).heap.setRc 0x40 ((RelySteps.box (-1)).1.rc - 1) }
        rw [show (RelySteps.box (-1)).1.rc - 1 = -2 by decide, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (List.Perm.refl _) rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The test, the call's own get** (`OwnGet`, an advance, `.open` to
`.checked`). -/
theorem getChk (cw : Nat → Prop) :
    OwnGet A (fun _ => False) 0 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) σ₁ σ₂ 0x100 0x40 where
  step := ⟨_, _, chkX⟩
  phase := .inr (.inl ⟨rfl, rfl, rfl, .persistent [], .open, .checked, List.mem_singleton_self _,
    .inr (.inl ⟨rfl, rfl⟩), pend₁₂, trivial⟩)
  hc := rfl
  mine := funext fun _ => (Nat.add_zero _).symm
  mineTok := rfl
  hfTok := rfl
  notQ := id
  seqOpen h := absurd h (by simp [σ₁])
  noRel := by decide

/-- **The landing, the call's own get** (`OwnGet`, an advance, `.checked`
to `.incd`). -/
theorem getCom (cw : Nat → Prop) :
    OwnGet A (fun _ => False) 0 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) σ₂ σ₃ 0x100 0x40 where
  step := ⟨_, _, comX⟩
  phase := .inr (.inl ⟨rfl, rfl, rfl, .persistent [], .checked, .incd, List.mem_singleton_self _,
    .inr (.inr ⟨rfl, rfl⟩), pend₂₃, trivial⟩)
  hc := rfl
  mine := funext fun _ => (Nat.add_zero _).symm
  mineTok := rfl
  hfTok := rfl
  notQ := id
  seqOpen h := absurd h (by simp [σ₂])
  noRel := by decide

def trG : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₂⟩, ⟨true, fun _ => 0, fun _ => 0, σ₃⟩]

def y₀ : Snapshot := ⟨cells (-1) 0, []⟩
def y₁ : Snapshot := ⟨cells (-1) 0, [tg]⟩
def y₂ : Snapshot := ⟨cells (-2) 0, []⟩

def histG : History :=
  ⟨y₀, [⟨.opens tg, some .getCheck, y₁⟩, ⟨.lands tg, some .getLand, y₂⟩]⟩

theorem shared_m1 : Shared (-1) := ⟨by decide, by decide⟩
theorem shared_m2 : Shared (-2) := ⟨by decide, by decide⟩
theorem not_frozen_m1 : ¬ Frozen (-1) := fun h => absurd h.2 (by decide)
theorem not_frozen_m2 : ¬ Frozen (-2) := fun h => absurd h.2 (by decide)

theorem tg_wf : tg.WF := ⟨by decide, by decide, rfl, rfl, by decide, rfl⟩

theorem histG_wf : ∀ x ∈ histG.cuts, x.WF := by
  intro x hx
  simp only [histG, History.cuts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact snap_wf (by unfold RcRange; decide) shared_m1 List.nodup_nil
      (fun _ h => absurd h List.not_mem_nil)
  · exact snap_wf (by unfold RcRange; decide) shared_m1 (by decide) fun t ht => by
      rw [List.mem_singleton.mp ht]; exact ⟨tg_wf, rfl⟩
  · exact snap_wf (by unfold RcRange; decide) shared_m2 List.nodup_nil
      (fun _ h => absurd h List.not_mem_nil)

theorem replay_openG : (Move.opens tg).replay y₀ y₁ := by
  refine ⟨rfl, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    simp only [Move.amountAt, ite_true]
    refine ⟨⟨fun _ => .inr ⟨shared_m1, Int.le_refl _⟩, fun _ h => absurd shared_m1 h⟩, ?_⟩
    rw [ite_eq_right not_frozen_m1]
  · exact replay_100 (rc := -1) (sp := 0) (l := []) _ rfl _ rfl

theorem replay_landG : (Move.lands tg).replay y₁ y₂ := by
  refine ⟨⟨by simp [y₁], by decide, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    have hn : (Move.lands tg).amountAt 0x40 = 1 := rfl
    simp only [hn]
    refine ⟨⟨shared_m1, by decide⟩, ?_⟩
    rw [ite_eq_right not_frozen_m2]
  · exact replay_100 (rc := -1) (sp := 0) (l := [tg]) _ rfl _ rfl

theorem histG_count : CountReplay histG := by
  refine ⟨histG_wf, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => absurd h not_frozen_m1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h not_frozen_0, fun _ => rfl⟩
  · rcases k with _ | _ | k
    · cases hx; cases hb; exact replay_openG
    · cases hx; cases hb; exact replay_landG
    · simp [histG] at hb

theorem heap_noneG {rc : Int} {a : Nat} (h1 : a ≠ 0x40) (h2 : a ≠ 0x100) :
    (Vw rc gx0).heap a = none := by
  have b1 : (a == 0x40) = false := beq_false_of_ne h1
  have b2 : (a == 0x100) = false := beq_false_of_ne h2
  simp [Vw, lw, LeanHeap.ofList, List.lookup, b1, b2]

theorem match_cellsG {rc : Int} {sp : Nat} {l : List Ticket} {g : GState}
    (hV : g.V.heap = (Vw rc gx0).heap) (hD : g.D = [])
    (hp : (l.map Ticket.record).Perm (g.pend.filter reservedAdd)) :
    Snapshot.matches ⟨cells rc sp, l⟩ g := by
  refine ⟨fun a => ?_, hp⟩
  rw [hD, hV]
  simp only [List.not_mem_nil, ite_false]
  by_cases e : a = 0x40
  · subst e; rfl
  · by_cases e' : a = 0x100
    · subst e'; rfl
    · rw [heap_noneG e e']
      simp [cells, e, e']

theorem histG_matches : ∀ (k : Nat) (x : Snapshot), histG.cuts[k]? = some x →
    x.matches (RunStep.last σ₁ (trG.take k)).g := by
  intro k x hx
  rcases k with _ | _ | _ | k
  · cases hx; exact match_cellsG rfl rfl (by decide)
  · cases hx; exact match_cellsG rfl rfl (by decide)
  · cases hx; exact match_cellsG rfl rfl (by decide)
  · simp [histG, History.cuts] at hx

/-- **The call's get replayed**: its test opens the get's ticket
(`getCheck`), its add lands it (`getLand`), each the call's own get at its
open window. -/
theorem get_replay : Replay CG histG [] σ₁ trG := by
  refine ⟨histG_count, rfl, GRunS.entryOK_nil _, histG_matches, fun k x b st hx hb hst => ?_⟩
  rcases k with _ | _ | k
  · cases hx; cases hb; cases hst
    exact ⟨rfl, ⟨fun t ht _ => absurd ht List.not_mem_nil, fun t ht _ => absurd ht List.not_mem_nil,
        fun _ => ⟨0x100, 0x40, getChk _⟩⟩,
      fun ⟨_, hw, _⟩ => by simp [trG, RunStep.last, σ₁, g₁, GState.writers, PendingOp.writer?] at hw,
      ⟨0x100, .persistent [], rfl, rfl, List.mem_singleton_self _, pend₁₂⟩, .get (getChk _)⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht _ => ⟨tg, rfl, ?_⟩, fun t ht _ => ⟨tg, rfl, ?_⟩,
        fun _ => ⟨0x100, 0x40, getCom _⟩⟩,
      fun ⟨_, hw, _⟩ => by
        simp [trG, RunStep.last, σ₂, g₂, GState.writers, PendingOp.writer?] at hw,
      ⟨0x100, .persistent [], rfl, rfl, List.mem_singleton_self _, pend₂₃⟩, .get (getCom _)⟩
    all_goals
      simp only [y₁, List.mem_singleton] at ht
      subst ht; rfl
  · simp [histG] at hb

/-- The get's landing in band: `-1 - 1` above `LEAN_RC_STUCK_ST`. -/
theorem get_inBand : LandingInBand histG := by
  intro k x b t v hx hb hm hv
  rcases k with _ | _ | k
  · cases hb; cases hm
  · cases hx; cases hb; cases hm
    simp [y₁, tg, cells] at hv
    subst hv; decide
  · simp [histG] at hb

/-- **The sequencing witness recovered** from the get's replay, the window
open at every cut. -/
theorem get_seq : GRunS.Seq CG.A CG.Ψ CG.Q₀ CG.Q CG.P CG.tid CG.hf [] σ₁ trG :=
  seq get_replay get_inBand

/-! ## Another thread, the call's get ticket -/

/-- **Another thread does not land the call's get ticket**: its record on
the ref the call's window names (`Ticket.ofCallGet`). -/
theorem env_not_land_callGet (W : List Nat) :
    ¬ EnvImage CG W σ₂ ⟨false, fun _ => 0, fun _ => 0, σ₃⟩ (.lands tg) :=
  fun h => h.2.1.2 ⟨0x100, .persistent [], rfl, rfl⟩

/-- **… nor open it.** -/
theorem env_not_open_callGet (W : List Nat) :
    ¬ EnvImage CG W σ₁ ⟨false, fun _ => 0, fun _ => 0, σ₂⟩ (.opens tg) :=
  fun h => h.2.1.2 ⟨0x100, .persistent [], rfl, rfl⟩

/-! ## The get labels, a stale check -/

/-- **`getLand` takes only a get's checked increment**: the race's stale
check of the call's is rejected under it. -/
theorem getLand_not_stale (C : Context) (W : List Nat) (x : Snapshot) (s : RunState) (st : RunStep) :
    ¬ CallImage C W x s st (.lands t0) .getLand :=
  fun ⟨_, _, ⟨_, _, h, _⟩, _⟩ => by cases h

/-- **… and `getCheck` likewise.** -/
theorem getCheck_not_stale (C : Context) (W : List Nat) (x : Snapshot) (s : RunState) (st : RunStep) :
    ¬ CallImage C W x s st (.opens t0) .getCheck :=
  fun ⟨_, _, ⟨_, _, h, _⟩, _⟩ => by cases h

/-! ## A stale-check landing at an open window -/

/-- The race's last cut with the call's window open. -/
def rW : RunState := ⟨R3, m₁, fun _ => False, fun _ => False, some 0x300⟩

/-- The race's cut before the call's landing with the call's window open. -/
def rO : RunState := ⟨R2, m₀, fun _ => False, fun _ => False, some 0x300⟩

/-- **The call's landing with its window open after it is rejected**, at
every label: it lowers the call's stale check, which no get does
(`WinGet.closed_of_lt`). -/
theorem stale_land_open_post (W : List Nat) (x : Snapshot) (m : Move) (l : CallLabel) :
    ¬ CallImage C W x (r R2 m₀) ⟨true, fun _ => 0, pInc, rW⟩ m l := fun ⟨⟨_, _, hwin⟩, _⟩ => by
  have := (hwin.closed_of_lt (t := 0) (a := 0x40) (by decide)).2
  simp [rW] at this

/-- **… and with it open before it.** -/
theorem stale_land_open_pre (W : List Nat) (x : Snapshot) (m : Move) (l : CallLabel) :
    ¬ CallImage C W x rO ⟨true, fun _ => 0, pInc, r R3 m₁⟩ m l := fun ⟨⟨_, _, hwin⟩, _⟩ => by
  have := (hwin.closed_of_lt (t := 0) (a := 0x40) (by decide)).1
  simp [rO] at this

/-- **The call's landing is no own step with its window open after it**
(`OwnStepS`'s `noWin`, GETWIN-2): `TempRunS.own_landR`'s landing at
`rW` would be a get of the call's (`OwnStepS.win`), and no get lowers a
stale check (`OwnGet.staleCheck_le`). -/
theorem not_own_land_open_post {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop}
    [DecidablePred cw] {hf c p : Nat → Nat} :
    ¬ OwnStepS A Ψ Q₀ Q tid cw hf c p (r R2 m₀) rW := fun h => by
  obtain ⟨_, _, g⟩ := h.win (.inr rfl)
  have := g.staleCheck_le 0 0x40
  revert this; decide

/-- **… nor with it open before it.** -/
theorem not_own_land_open_pre {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop}
    [DecidablePred cw] {hf c p : Nat → Nat} :
    ¬ OwnStepS A Ψ Q₀ Q tid cw hf c p rO (r R3 m₁) := fun h => by
  obtain ⟨_, _, g⟩ := h.win (.inl rfl)
  have := g.staleCheck_le 0 0x40
  revert this; decide

/-! ## Main's image, the guard removed -/

/-- **Main's `CallImage`, the guard removed** (test-local): every arm
byte-identical to main's (9d45a77e). The get labels' arms are `False`
only because `CallLabel` gained the constructors `getCheck` and
`getLand`: main's catch-all `| _, _ => False` covers them. -/
def CallImageU (C : Context) (W : List Nat) (x : Snapshot)
    (s : RunState) (st : RunStep) (m : Move) (l : CallLabel) : Prop :=
  (∀ t ∈ x.opened, t.ofCall C.tid → ∃ u, m = .lands u ∧ u.id = t.id) ∧
  match m, l with
  | .ordinary, .ordinary =>
      ¬ WriterActive W s.g ∧ ¬ WriterActive (s.g.callW W st.post.g) st.post.g ∧ OwnImage C W s st
  | .ordinary, .zero a path =>
      ¬ WriterActive W s.g ∧ ¬ WriterActive (s.g.callW W st.post.g) st.post.g ∧ OwnImage C W s st ∧
      st.c = zeroRefs ∧ st.p = zeroRefs ∧
      EnvPrimX C.A zeroRefs zeroRefs s.g st.post.g ∧
      IncRefN a 0 s.g.V s.g.rd (.ok (st.post.g.V, st.post.g.rd)) ∧
      ∃ v, x.live a = some v ∧ path.OK v.rc
  | .ordinary, .writer w =>
      OwnImage C W s st ∧ (w.dst ∈ W ∨ w.dst ∈ s.g.callW W st.post.g) ∧
      st.post.g.pend.count (.writer w) ≠ s.g.pend.count (.writer w) ∧
      (PendStepX C.A st.c st.p s.g st.post.g ∨
        ∃ a n, WriterSettle C.A w a n s.g st.post.g)
  | .opens t, .check r =>
      t.ofCall C.tid ∧ t.origin W s.g ∧ isUnstuckMt r = true ∧
      st.post.g.pend = t.record :: s.g.pend ∧
      PendStepX C.A st.c st.p s.g st.post.g ∧ OwnImage C W s st
  | .lands t, .land => CallLand C W t s st
  | _, _ => False

/-- **Main's `EnvImage`, the guard removed** (test-local): byte-identical
to main's (9d45a77e) but for its name. -/
def EnvImageU (C : Context) (W : List Nat) (s : RunState) (st : RunStep)
    (m : Move) : Prop :=
  OtherStepT C.A C.Ψ C.Q C.P C.tid (· ∈ W) C.hf st.c st.p s st.post ∧
  match m with
  | .ordinary => True
  | .opens t => ¬ t.ofCall C.tid ∧ PendStepX C.A st.c st.p s.g st.post.g
  | .lands t =>
      ¬ t.ofCall C.tid ∧
      match t.record with
      | .staleCheck tid a =>
          (st.c = zeroRefs ∧ st.p = t.refs ∧
            CheckedLand C.A tid a t.amount s.g st.post.g) ∨
          (st.c = zeroRefs ∧ st.p = zeroRefs ∧
            ∃ w, WriterLand C.A tid w a t.amount s.g st.post.g)
      | .acquire _ _ _ | .refGet _ _ .checked _ =>
          st.c = zeroRefs ∧ st.p = zeroRefs ∧
          PendStepX C.A zeroRefs zeroRefs s.g st.post.g
      | _ => False

/-- **Main's `Replay`, over the images without the guard** (test-local):
byte-identical to main's (9d45a77e) but for its name and the images'. -/
def ReplayU (C : Context) (h : History) (W : List Nat) (s : RunState)
    (tr : List RunStep) : Prop :=
  CountReplay h ∧ h.blocks.length = tr.length ∧ GRunS.EntryOK W s ∧
  (∀ (k : Nat) (x : Snapshot), h.cuts[k]? = some x → x.matches (RunStep.last s (tr.take k)).g) ∧
  ∀ (k : Nat) (x : Snapshot) (b : Block) (st : RunStep), h.cuts[k]? = some x → h.blocks[k]? = some b → tr[k]? = some st →
    let pre := RunStep.last s (tr.take k)
    let liveW := GRunS.endW W s (tr.take k)
    st.own = b.call.isSome ∧
    match b.call with
    | some l => CallImageU C liveW x pre st b.motion l
    | none => EnvImageU C liveW pre st b.motion

/-! ## Meaning unchanged at no window -/

/-- **At a step with the call's window closed at both ends, `CallImage` is
main's, the guard removed**: no ticket is the call's get ticket, `WinGet`
is vacuous, and the get labels' arms, which ask the window open, are
`False`. -/
theorem callImage_iff_none {C : Context} {W : List Nat} {x : Snapshot} {s : RunState}
    {st : RunStep} {m : Move} {l : CallLabel}
    (hw : s.callWin = none) (hw' : st.post.callWin = none) :
    CallImage C W x s st m l ↔ CallImageU C W x s st m l := by
  constructor
  · rintro ⟨⟨h1, -, -⟩, h2⟩
    refine ⟨h1, ?_⟩
    cases m <;> cases l <;> first
      | exact h2
      | (obtain ⟨-, ⟨_, _, -, h, -⟩, -⟩ := h2; rw [hw] at h; cases h)
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun _ _ h => absurd h (Ticket.not_ofCallGet hw), WinGet.of_none hw hw'⟩, ?_⟩
    cases m <;> cases l <;> first | exact h2 | exact h2.elim

/-- **At a step with the call's window closed before it, `EnvImage` is
main's, the guard removed.** -/
theorem envImage_iff_none {C : Context} {W : List Nat} {s : RunState} {st : RunStep} {m : Move}
    (hw : s.callWin = none) : EnvImage C W s st m ↔ EnvImageU C W s st m := by
  cases m with
  | ordinary => exact Iff.rfl
  | opens t =>
    exact ⟨fun ⟨h, ⟨a, _⟩, b⟩ => ⟨h, a, b⟩, fun ⟨h, a, b⟩ => ⟨h, ⟨a, Ticket.not_ofCallGet hw⟩, b⟩⟩
  | lands t =>
    exact ⟨fun ⟨h, ⟨a, _⟩, b⟩ => ⟨h, a, b⟩, fun ⟨h, a, b⟩ => ⟨h, ⟨a, Ticket.not_ofCallGet hw⟩, b⟩⟩

/-- **With the call's window closed at every cut of a run, `Replay` is
main's, the guard removed**: each step's two ends are cuts. -/
theorem replay_iff_none {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep}
    (hw : ∀ k ≤ tr.length, (RunStep.last s (tr.take k)).callWin = none) :
    Replay C h W s tr ↔ ReplayU C h W s tr := by
  have key : ∀ k st, tr[k]? = some st →
      (RunStep.last s (tr.take k)).callWin = none ∧ st.post.callWin = none := by
    intro k st hst
    have hk := (List.getElem?_eq_some_iff.mp hst).1
    refine ⟨hw k (by omega), ?_⟩
    have e : RunStep.last s (tr.take (k + 1)) = st.post := by
      rw [List.take_add_one, hst]; exact RunStep.last_append s _ st
    rw [← e]; exact hw (k + 1) (by omega)
  unfold Replay ReplayU
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  refine forall_congr' fun k => forall_congr' fun x => forall_congr' fun b => forall_congr' fun st => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun hst => ?_
  obtain ⟨h0, h1⟩ := key k st hst
  refine and_congr Iff.rfl ?_
  cases b.call with
  | some l => exact callImage_iff_none h0 h1
  | none => exact envImage_iff_none h0

/-- **The race, at no window**: its replay is main's. -/
theorem race_replayU : ReplayU C hist [] (r Rm m₀) tr :=
  (replay_iff_none fun k hk => by
    rcases k with _ | _ | _ | _ | _ | k
    all_goals first | rfl | exact absurd hk (by simp [tr])).mp race_replay

/-! ## The image narrowed -/

/-- The race with the call's window open at its last cut. -/
def trW : List RunStep :=
  [⟨false, fun _ => 0, fun _ => 0, r R0 m₀⟩, ⟨true, fun _ => 0, fun _ => 0, r R1 m₀⟩,
    ⟨false, fun _ => 0, pInc, r R2 m₀⟩, ⟨true, fun _ => 0, pInc, rW⟩]

theorem trW_matches : ∀ (k : Nat) (x : Snapshot), hist.cuts[k]? = some x →
    x.matches (RunStep.last (r Rm m₀) (trW.take k)).g := by
  intro k x hx
  rcases k with _ | _ | _ | _ | _ | k
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · cases hx; exact match_cells rfl rfl (by decide)
  · simp [hist, History.cuts] at hx

/-- **Main's image admits the race with its last cut's window open**: the
call's landing does not read the window. -/
theorem wide_replayU : ReplayU C hist [] (r Rm m₀) trW := by
  refine ⟨hist_count, rfl, GRunS.entryOK_nil _, trW_matches, fun k x b st hx hb hst => ?_⟩
  rcases k with _ | _ | _ | _ | k
  · cases hx; cases hb; cases hst
    exact ⟨rfl, envC1, fun h => by simp [Ticket.ofCall, t1, C] at h, checkT1⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, fun t ht ho => ?_, rfl, fun ⟨_, hw, _⟩ => by
        simp [trW, RunStep.last, r, R0, Rm, GState.writers, PendingOp.writer?] at hw,
      by decide, rfl, checkR, own_checkR⟩
    simp only [x1, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; cases ho
  · cases hx; cases hb; cases hst
    exact ⟨rfl, envT1, fun h => by simp [Ticket.ofCall, t1, C] at h, .inl ⟨rfl, rfl, landT1⟩⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, fun t ht _ => ⟨t0, rfl, ?_⟩, rfl,
      fun ⟨_, hw, _⟩ => by
        simp [trW, RunStep.last, r, R2, R1, TempRunS.R1a, R0, Rm, GState.writers,
          PendingOp.writer?] at hw, rfl, rfl, rfl,
      GState.callIdle_nil rfl, rawR, rfl, access R2, rfl⟩
    simp only [x3, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; rfl
  · simp [hist] at hb

/-- **… and `Replay` does not** (`stale_land_open_post`). -/
theorem wide_not_replay : ¬ Replay C hist [] (r Rm m₀) trW := fun hr =>
  stale_land_open_post _ _ _ _ (hr.2.2.2.2 3 _ _ _ rfl rfl rfl).2

/-- **No `GRunS.Seq` witness for it, at any parameters**: its last step,
the window open after it, would be a get of the call's (`OwnStepS.win`:
the other arms run with the window closed), and no get lowers a stale
check (`OwnGet.staleCheck_le`). -/
theorem wide_not_seq {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} : ¬ GRunS.Seq A Ψ Q₀ Q P tid hf W (r Rm m₀) trW := by
  intro h
  unfold trW at h
  cases h; rename_i h
  cases h; rename_i h
  cases h; rename_i h
  cases h; rename_i step _
  obtain ⟨_, _, g⟩ := step.win (.inr rfl)
  have := g.staleCheck_le 0 0x40
  revert this; decide

/-- **… nor a witness of `GRunS.SeqOn`'s unrestricted instance**
(`GRunS.seq_iff_seqOn`). -/
theorem wide_not_seqOn {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} :
    ¬ GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ Q₀ Q tid hf) GRunS.envAny Q P tid hf W ()
      (r Rm m₀) trW () := fun h =>
  wide_not_seq (GRunS.seq_iff_seqOn.mpr h)

/-! ## The call's get retires an increment in flight (GETWIN-2)

From `GetSplit`'s state before the get (`σG₀`, nothing in flight, a state
of the discipline: `discG₀`), the call's opening of its window on the
persistent `x` (`openG₀`) and its test (`getChk`) are its own get steps,
so `DisciplineS` holds at `σ₂` (`discG₂`, by `DisciplineS.ownGetOpen` and
`DisciplineS.ownGet`). The call's landing of the add (`getCom`) retires
the ledger's `incPending` entry of the box: main's
`OwnStepS.count_le_S`, without the premise `hi` it now takes, is false
there (`count_le_S_needs_hi`), and so is main's `OwnStepS.nil_count_le`,
without its window closed at one end (`nil_count_le_needs_hw`). -/

/-- Before the call's get: `GetSplit`'s `g₀`, the call holding nothing,
its window closed. -/
def σG₀ : RunState := ⟨GetSplit.g₀, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- **Before the get, a state of the discipline protecting nothing**:
nothing in flight, the box's one reference `x`'s slot. -/
theorem discG₀ : Discipline (fun _ => False) (fun _ => 0) σG₀ where
  noCallLoan _ h := absurd h List.not_mem_nil
  inv := ⟨GetSplit.inv₀, fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun _ => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lw (-1) GetSplit.gx)
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σG₀, GetSplit.g₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σG₀, GetSplit.g₀]) fun _ _ => by simp [σG₀, GetSplit.g₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The opening, a step of the split relation** (`PendStepX.getOpen`,
`GetSplit.open₁`'s premises), `x` its own lender. -/
theorem openG₀ :
    PendStepX A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) GetSplit.g₀ g₁ := by
  refine PendStepX.getOpen (x := 0x100) (w := 0x40) (h := GetWindow.gPHdr) (size := 16)
    (l := .persistent []) rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inr (.inl ⟨rfl, GetSplit.gx, rfl, rfl⟩), (fun _ h => by cases h), List.not_mem_nil,
      fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) ?_ (funext GetSplit.held_g₁)
    rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun h => absurd h (GetSplit.not_objAt_x _ _))
  show Vw (-1) gx0 = { Vw (-1) GetSplit.gx with heap := (Vw (-1) GetSplit.gx).heap.set 0x100 gx0 }
  rw [GetSplit.set_Vw]; rfl

/-- **The call's window opened on `x`** (`DisciplineS.ownGetOpen` from
`discG₀`): its one record lent by the persistent `x`, which the call's
loan funds (`RunState.CallLoan`). -/
theorem discG₁ : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [] σ₁ :=
  (DisciplineS.ownGetOpen (Q := fun _ => False) (s := σG₀) (s' := σ₁)
    ((DisciplineS.iff_nil rfl).mpr discG₀) openG₀ rfl rfl rfl trivial rfl rfl rfl id
    (GState.callIdle_nil rfl)).1

/-- **The get's test passed, the call's own get** (`DisciplineS.ownGet`,
`getChk`). -/
theorem discG₂ : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [] σ₂ :=
  discG₁.ownGet (V := []) (getChk _)

/-- **Main's `OwnStepS.count_le_S` needs the increment in flight
excluded** (`hi`): every hypothesis of its text holds at the call's own
landing of its get's add (`getCom`, from `σ₂`, a state of `DisciplineS`:
`discG₂`), at the box's `incPending` entry, which the landing retires
(`PendStepX.getCommit`), and its conclusion fails there. -/
theorem count_le_S_needs_hi :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
      {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {cw : Nat → Prop} [DecidablePred cw],
      OwnStepS A Ψ Q₀ Q tid cw hf c p s s' → DisciplineS Q P hf W s → ∀ {y : InFlight},
        y.src = none → (∀ r b, y ≠ .edgeInc r b) → s.g.L.count y ≤ s'.g.L.count y := fun h => by
  have := h (A := A) (Ψ := []) (Q₀ := fun _ => False) (cw := fun _ => False)
    (OwnStepS.get (getCom _)) discG₂ (y := .incPending 0x40) rfl (fun _ _ e => by cases e)
  revert this; decide

/-- **Main's `OwnStepS.nil_count_le` needs the window closed at one end**
(`hw`): the same landing (`getCom`, the call attributed no writer, its
window open at both ends) meets every hypothesis of main's text and
retires the box's `incPending` entry. -/
theorem nil_count_le_needs_hw :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat}
      {s s' : RunState},
      OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s' → s.g.Inv → ∀ {y : InFlight},
        y.src = none → s.g.L.count y ≤ s'.g.L.count y := fun h => by
  have := h (A := A) (Ψ := []) (OwnStepS.get (getCom _)) discG₂.inv (y := .incPending 0x40) rfl
  revert this; decide

/-! ## The call's get matched to a witness -/

section GetMatch

open LeanObjectModel.ActorWitness (ActorId Lifetime Modification CheckedAdd C11Witness Coherent
  oneOpenCheck)

/-- The get's checked add on the box by actor `a`: its test read the
box's first modification (`-1`), its RMW the second (`-2`). -/
def cGet (a : ActorId) : CheckedAdd := ⟨a, ⟨0x40, 0⟩, 1, 0, 0, some (1, 1)⟩

/-- The box's modifications, its second `a`'s RMW, with the checked adds
`cs`. -/
def wGetL (a : ActorId) (cs : List CheckedAdd) : C11Witness :=
  ⟨fun o => if o = ⟨0x40, 0⟩ then [⟨-1, none⟩, ⟨-2, some (a, 1)⟩]
    else if o = ⟨0x100, 0⟩ then [⟨0, none⟩] else [], cs⟩

/-- A witness of the get with its checked add by `a`, the box's second
modification `a`'s RMW. -/
def wGet (a : ActorId) : C11Witness := wGetL a [cGet a]

theorem wGet_coherent (a : ActorId) : Coherent (wGet a) := by
  intro c hc
  simp only [wGet, wGetL, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  refine ⟨(by decide : 0 < 1), (by decide : 1 ≤ Layout.rcIncMax), ⟨_, rfl, by decide⟩,
    fun k w p _ _ hp => absurd hp (Nat.not_lt_zero _), fun p k hl => ?_⟩
  cases hl
  exact ⟨(by decide : 0 < 1), (by decide : 0 < 1), _, _, rfl, rfl, rfl,
    (by decide : (-2 : Int) = wrap32 (-1 - 1))⟩

/-- The box's current modification at each cut: its first until the
get's add lands, its second at the last cut. -/
def modG (k a : Nat) : Nat := if a = 0x40 ∧ 2 ≤ k then 1 else 0

/-- **The call's match, whoever's adds** (`get_base`): `CallWitnessMatch`
holds for the get's history and the witness with any checked adds `cs`,
the box's RMW by any actor `α`, at any records `rec`. The history has no
call check or call landing, and no field of `CallWitnessMatch` names the
records of a get block. -/
def get_base (α : ActorId) (cs : List CheckedAdd) (rec : Nat → Nat) :
    CallWitnessMatch CG histG (wGetL α cs) where
  incarnation := 0
  birth _ _ := 0
  modAt := modG
  record := rec
  cut k x a v hx hv := by
    rcases k with _ | _ | _ | k
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · simp [histG, History.cuts] at hx
  sameLife _ _ _ _ _ _ _ _ _ _ := rfl
  modMono k _ _ a _ _ _ _ _ _ := by
    unfold modG; split <;> split <;> omega
  frozenWrites k _ _ a _ _ _ _ _ _ _ _ := by
    unfold modG; split <;> split <;> omega
  check j b r t hb hl _ := by
    rcases j with _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histG] at hb
  land l b t hb hl _ := by
    rcases l with _ | _ | l
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histG] at hb
  pair j _ bj _ _ _ hbj hlj _ _ _ := by
    rcases j with _ | _ | j
    · cases hbj; cases hlj
    · cases hbj; cases hlj
    · simp [histG] at hbj
  exitOpen j b r t c p m hb hl := by
    rcases j with _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histG] at hb

/-- **The call's get matched** (`get_match`): with the get's checked add
the call's (`⟨CG.tid, 0⟩`), the extension holds: the get's test and
landing each match its record, the actor the call's (`getCheck`,
`getLand`). -/
def get_match : CallWitnessMatchGet CG histG (wGet ⟨0, 0⟩) where
  toCallWitnessMatch := get_base ⟨0, 0⟩ [cGet ⟨0, 0⟩] fun _ => 0
  getCheck j b t hb hl hm := by
    rcases j with _ | _ | j
    · cases hb; cases hm
      exact ⟨cGet ⟨0, 0⟩, rfl, rfl, rfl, rfl⟩
    · cases hb; cases hl
    · simp [histG] at hb
  getLand l b t hb hl hm := by
    rcases l with _ | _ | l
    · cases hb; cases hl
    · cases hb; cases hm
      exact ⟨cGet ⟨0, 0⟩, 1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [histG] at hb
  getPair _ _ _ _ _ _ _ _ _ _ := rfl
  getExitOpen j b _ _ _ _ hb hl _ hlast := by
    rcases j with _ | _ | j
    · have h := hlast 1 ⟨.lands tg, some .getLand, y₂⟩ (by decide) rfl
      simp at h
    · cases hb; cases hl
    · simp [histG] at hb

/-- **Another thread's checked add is not the call's get**
(`get_other_no_match`): the same witness with the get's checked add, and
its RMW, thread 1's (coherent, `wGet_coherent`), has a base match
(`get_base ⟨1, 0⟩ [cGet ⟨1, 0⟩]`) but no extended one: the get's test (`getCheck`)
names the call's actor. -/
theorem get_other_no_match : ¬ Nonempty (CallWitnessMatchGet CG histG (wGet ⟨1, 0⟩)) := by
  rintro ⟨m⟩
  obtain ⟨c, hc, ha, -⟩ := m.getCheck 0 ⟨.opens tg, some .getCheck, y₁⟩ tg rfl rfl rfl
  have hc' : c ∈ [cGet ⟨1, 0⟩] := List.mem_of_getElem? hc
  rw [List.mem_singleton] at hc'
  subst hc'
  have h1 : (1 : Nat) = 0 := congrArg ActorId.tid ha
  exact absurd h1 (by decide)

/-- A later test that never lands, by `a`: at program position 2, after
the get's add landed at 1, reading that landing (the second
modification). -/
def cOpen (a : ActorId) : CheckedAdd := ⟨a, ⟨0x40, 0⟩, 1, 2, 1, none⟩

/-- Two checked adds of the call's: the get's add, tested and landed, and
a later one tested and never landed. -/
def wTwo : C11Witness := wGetL ⟨0, 0⟩ [cOpen ⟨0, 0⟩, cGet ⟨0, 0⟩]

/-- The later test's laws: it reads the get's landing, its actor's own
earlier RMW. -/
theorem cOpen_coherent (a b : ActorId) :
    let c := cOpen a
    0 < c.amount ∧ c.amount ≤ Layout.rcIncMax ∧
    (∃ w, ((wGetL b []).mo c.target)[c.source]? = some w ∧ isUnstuckMt w.rc = true) ∧
    (∀ k w p, ((wGetL b []).mo c.target)[k]? = some w →
      w.writer = some (c.actor, p) → p < c.check → k ≤ c.source) ∧
    ∀ p k, c.land = some (p, k) → False := by
  refine ⟨(by decide : 0 < 1), (by decide : 1 ≤ Layout.rcIncMax),
    ⟨_, rfl, (by decide : isUnstuckMt (-2) = true)⟩, fun k w p hk _ _ => ?_, fun p k hl => by cases hl⟩
  rcases k with _ | _ | k
  · exact Nat.zero_le _
  · exact Nat.le_refl _
  · simp [cOpen, wGetL] at hk

theorem wGetL_coherent (b : ActorId) : Coherent (wGetL b [cOpen ⟨0, 0⟩, cGet b]) := by
  intro c hc
  simp only [wGetL, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := cOpen_coherent ⟨0, 0⟩ b
    exact ⟨h1, h2, h3, h4, fun p k hl => (h5 p k hl).elim⟩
  · exact wGet_coherent b _ (List.mem_singleton_self _)

/-- `wTwo` meets the witness's own laws: the call has one open checked add
at each program position (the get's at 0 and 1, the later test's from 2). -/
theorem wTwo_coherent : Coherent wTwo := wGetL_coherent ⟨0, 0⟩

open Classical in
theorem wTwo_one : oneOpenCheck wTwo := by
  intro a p
  simp only [wTwo, wGetL, List.filter_cons, List.filter_nil]
  by_cases hp : 2 ≤ p
  · have : decide ((cGet ⟨0, 0⟩).actor = a ∧ (cGet ⟨0, 0⟩).check ≤ p ∧
        ∀ q k, (cGet ⟨0, 0⟩).land = some (q, k) → p ≤ q) = false :=
      decide_eq_false fun h => by have := h.2.2 1 1 rfl; omega
    rw [this]
    simp only [Bool.false_eq_true, ite_false]
    split <;> simp
  · have : decide ((cOpen ⟨0, 0⟩).actor = a ∧ (cOpen ⟨0, 0⟩).check ≤ p ∧
        ∀ q k, (cOpen ⟨0, 0⟩).land = some (q, k) → p ≤ q) = false :=
      decide_eq_false fun h => by have := h.2.1; simp [cOpen] at this; omega
    rw [this]
    simp only [Bool.false_eq_true, ite_false]
    split <;> simp

/-- The test's record the first add (the call's, of the ticket's lifetime
and amount): `getCheck` at the records `id`. -/
theorem two_getCheck : ∀ (j : Nat) (b : Block) (t : Ticket), histG.blocks[j]? = some b →
    b.call = some .getCheck → b.motion = .opens t →
    ∃ c, wTwo.checks[j]? = some c ∧ c.actor = ⟨CG.tid, 0⟩ ∧
      c.target = ⟨t.target, 0⟩ ∧ c.amount = t.amount := by
  intro j b t hb hl hm
  rcases j with _ | _ | j
  · cases hb; cases hm
    exact ⟨cOpen ⟨0, 0⟩, rfl, rfl, rfl, rfl⟩
  · cases hb; cases hl
  · simp [histG] at hb

/-- The landing's record the second add (the call's, landed at the
post-cut's modification): `getLand` at the records `id`. -/
theorem two_getLand : ∀ (l : Nat) (b : Block) (t : Ticket), histG.blocks[l]? = some b →
    b.call = some .getLand → b.motion = .lands t →
    ∃ c p, wTwo.checks[l]? = some c ∧ c.actor = ⟨CG.tid, 0⟩ ∧
      c.target = ⟨t.target, 0⟩ ∧ c.amount = t.amount ∧ c.land = some (p, modG (l + 1) t.target) ∧
      modG l t.target + 1 = modG (l + 1) t.target := by
  intro l b t hb hl hm
  rcases l with _ | _ | l
  · cases hb; cases hl
  · cases hb; cases hm
    exact ⟨cGet ⟨0, 0⟩, 1, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [histG] at hb

/-- **The test and its landing are one checked add** (`two_records_no_pair`):
with the test's record and the landing's two distinct adds of the call's
(the records `id` on `wTwo`, a witness meeting `Coherent` and
`oneOpenCheck`, `wTwo_coherent`, `wTwo_one`), the base match holds
(`get_base`) and so do the test's and the landing's actor, lifetime and
amount (`two_getCheck`, `two_getLand`), but no extended match has that
base: `getPair` makes the landing's record the test's, and the witness's
own laws do not (the later test is a later program position). -/
theorem two_records_no_pair :
    ¬ ∃ m : CallWitnessMatchGet CG histG wTwo,
      m.toCallWitnessMatch = get_base ⟨0, 0⟩ [cOpen ⟨0, 0⟩, cGet ⟨0, 0⟩] id := by
  rintro ⟨m, hm⟩
  have h := m.getPair 0 1 _ _ (by decide) rfl rfl rfl rfl (fun _ _ h1 h2 _ => absurd h2 (Nat.not_lt.mpr h1))
  rw [hm] at h
  exact absurd h (by decide)

/-- The get's add landed by thread 1, the call's test never landed. -/
def wMix : C11Witness := wGetL ⟨1, 0⟩ [cOpen ⟨0, 0⟩, cGet ⟨1, 0⟩]

theorem wMix_coherent : Coherent wMix := wGetL_coherent ⟨1, 0⟩

/-- Its test's record can be the call's, of the ticket's lifetime and
amount (`getCheck` at record 0). -/
theorem mix_getCheck : ∀ (j : Nat) (b : Block) (t : Ticket), histG.blocks[j]? = some b →
    b.call = some .getCheck → b.motion = .opens t →
    ∃ c, wMix.checks[0]? = some c ∧ c.actor = ⟨CG.tid, 0⟩ ∧
      c.target = ⟨t.target, 0⟩ ∧ c.amount = t.amount := by
  intro j b t hb hl hm
  rcases j with _ | _ | j
  · cases hb; cases hm
    exact ⟨cOpen ⟨0, 0⟩, rfl, rfl, rfl, rfl⟩
  · cases hb; cases hl
  · simp [histG] at hb

/-- **The landing names the call's actor** (`getLand_other_no_match`): on
`wMix` (coherent, `wMix_coherent`), whose base match holds
(`get_base ⟨1, 0⟩`), no extended match exists, at any records: the only
landed add is thread 1's and the call's never lands, so `getLand` fails
(at its land clause for the call's add, its actor clause for thread 1's),
while `getCheck` can hold (`mix_getCheck`). -/
theorem getLand_other_no_match : ¬ Nonempty (CallWitnessMatchGet CG histG wMix) := by
  rintro ⟨m⟩
  obtain ⟨c, p, hc, ha, -, -, hl, -⟩ := m.getLand 1 ⟨.lands tg, some .getLand, y₂⟩ tg rfl rfl rfl
  have hc' : c ∈ [cOpen ⟨0, 0⟩, cGet ⟨1, 0⟩] := List.mem_of_getElem? hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · cases hl
  · have h1 : (1 : Nat) = 0 := congrArg ActorId.tid ha
    exact absurd h1 (by decide)

/-! ### An unlanded get test (`getExitOpen`) -/

/-- After the test, another thread's block moves the box to `-2`. -/
def y₁E : Snapshot := ⟨cells (-2) 0, [tg]⟩

/-- The get's test, then an environment block: the call's last own step
is its test. -/
def histGE : History :=
  ⟨y₀, [⟨.opens tg, some .getCheck, y₁⟩, ⟨.ordinary, none, y₁E⟩]⟩

/-- The box's modifications: thread 1's at `-2`, then the call's landing
at `-3`, after the history's last cut. -/
def wGE : C11Witness :=
  ⟨fun o => if o = ⟨0x40, 0⟩ then [⟨-1, none⟩, ⟨-2, some (⟨1, 0⟩, 1)⟩, ⟨-3, some (⟨0, 0⟩, 1)⟩]
    else if o = ⟨0x100, 0⟩ then [⟨0, none⟩] else [], [⟨⟨0, 0⟩, ⟨0x40, 0⟩, 1, 0, 0, some (1, 2)⟩]⟩

theorem wGE_coherent : Coherent wGE := by
  intro c hc
  simp only [wGE, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  refine ⟨(by decide : 0 < 1), (by decide : 1 ≤ Layout.rcIncMax), ⟨_, rfl, by decide⟩,
    fun k w p _ _ hp => absurd hp (Nat.not_lt_zero _), fun p k hl => ?_⟩
  cases hl
  exact ⟨(by decide : 0 < 1), (by decide : 0 < 2), _, _, rfl, rfl, rfl,
    (by decide : (-3 : Int) = wrap32 (-2 - 1))⟩

/-- **An unlanded get test matched** (`getE_match`, `getExitOpen`
non-vacuous): the call's add lands after the last cut's modification
(`2`, past thread 1's at `1`). -/
def getE_match : CallWitnessMatchGet CG histGE wGE where
  incarnation := 0
  birth _ _ := 0
  modAt := modG
  record _ := 0
  cut k x a v hx hv := by
    rcases k with _ | _ | _ | k
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · simp [histGE, History.cuts] at hx
  sameLife _ _ _ _ _ _ _ _ _ _ := rfl
  modMono k _ _ a _ _ _ _ _ _ := by
    unfold modG; split <;> split <;> omega
  frozenWrites k _ _ a _ _ _ _ _ _ _ _ := by
    unfold modG; split <;> split <;> omega
  check j b r t hb hl _ := by
    rcases j with _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histGE] at hb
  land l b t hb hl _ := by
    rcases l with _ | _ | l
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histGE] at hb
  pair j _ bj _ _ _ hbj hlj _ _ _ := by
    rcases j with _ | _ | j
    · cases hbj; cases hlj
    · cases hbj; cases hlj
    · simp [histGE] at hbj
  exitOpen j b r t c p m hb hl := by
    rcases j with _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histGE] at hb
  getCheck j b t hb hl hm := by
    rcases j with _ | _ | j
    · cases hb; cases hm
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · cases hb; cases hl
    · simp [histGE] at hb
  getLand l b t hb hl _ := by
    rcases l with _ | _ | l
    · cases hb; cases hl
    · cases hb; cases hl
    · simp [histGE] at hb
  getPair _ l _ _ _ _ _ hbl hll _ := by
    rcases l with _ | _ | l
    · cases hbl; cases hll
    · cases hbl; cases hll
    · simp [histGE] at hbl
  getExitOpen j b t c p m hb hl hm _ hc hland k x v hjk hx _ _ := by
    rcases j with _ | _ | j
    · cases hb; cases hm
      have hc' := List.mem_of_getElem? hc
      simp only [wGE, List.mem_singleton] at hc'
      subst hc'
      cases hland
      rcases k with _ | _ | _ | k
      · exact absurd hjk (Nat.lt_irrefl 0)
      · show modG 1 0x40 < 2; decide
      · show modG 2 0x40 < 2; decide
      · simp [histGE, History.cuts] at hx
    · cases hb; cases hl
    · simp [histGE] at hb

/-- **A get test landed too early** (`getE_early_no_match`): the get's
witness of `get_match` (`wGet ⟨0, 0⟩`, coherent), the call's add landing at
the box's second modification, matches no extended match on `histGE`:
there the second modification is the last cut's (`cut`), made by another
thread's block, and the call's test has no later own step, so
`getExitOpen` asks the landing after it. -/
theorem getE_early_no_match : ¬ Nonempty (CallWitnessMatchGet CG histGE (wGet ⟨0, 0⟩)) := by
  rintro ⟨m⟩
  obtain ⟨c, hc, -⟩ := m.getCheck 0 ⟨.opens tg, some .getCheck, y₁⟩ tg rfl rfl rfl
  have hc' : c ∈ [cGet ⟨0, 0⟩] := List.mem_of_getElem? hc
  rw [List.mem_singleton] at hc'
  subst hc'
  -- the last cut's count, `-2`, is the box's second modification, of the add's lifetime
  obtain ⟨mo, hmo, hrc⟩ := m.cut 2 y₁E 0x40 ⟨-2, 0⟩ rfl rfl
  have hb : m.birth 2 0x40 = 0 := by
    by_cases hne : m.birth 2 0x40 = 0
    · exact hne
    · have : (wGet ⟨0, 0⟩).mo ⟨0x40, m.birth 2 0x40⟩ = [] := by
        simp [wGet, wGetL, hne]
      rw [this] at hmo; cases hmo
  rw [hb] at hmo
  have hk : m.modAt 2 0x40 = 1 := by
    rcases h : m.modAt 2 0x40 with _ | _ | k
    · rw [h] at hmo; cases hmo; exact absurd hrc (by decide)
    · rfl
    · rw [h] at hmo; simp [wGet, wGetL] at hmo
  have := m.getExitOpen 0 ⟨.opens tg, some .getCheck, y₁⟩ tg (cGet ⟨0, 0⟩) 1 1 rfl rfl rfl
    (fun k _ h1 h2 => by
      rcases k with _ | _ | k
      · exact absurd h1 (Nat.lt_irrefl 0)
      · cases h2; rfl
      · simp [histGE] at h2)
    hc rfl 2 y₁E ⟨-2, 0⟩ (by decide) rfl rfl
    (by show (⟨0x40, m.birth 2 0x40⟩ : Lifetime) = _; rw [hb]; rfl)
  change m.modAt 2 0x40 < 1 at this
  rw [hk] at this
  exact absurd this (Nat.lt_irrefl 1)

end GetMatch

end LeanObjectModelTests.EpisodeReplayGet
