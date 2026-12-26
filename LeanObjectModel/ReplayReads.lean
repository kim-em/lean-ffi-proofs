/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.EpisodeReplay

/-!
# A replay's call checks read from the witness (OPSPLIT 3, REPLAY-READS)

`EpisodeReplay.Replay` constrains a call check's observed count (`.check
r`) only to pass, and the per-location witness
(`ActorWitness.C11Witness`) constrains only the checks it records. This
file relates the two through an explicit correspondence,
`CallWitnessMatch C h w`, between one replayed history `h` and one witness
`w`, and proves what it gives.

**The correspondence is a premise, not a fact.** Nothing here shows that
a replay and a witness of one execution are related by a
`CallWitnessMatch`: the replay records neither the modification a check
read nor a count's allocation, and the witness records no block of the
replay. A theorem using these results takes the match as a hypothesis,
proved for its replay and witness (as the tests do for theirs).
A selected execution satisfying `EventsOK` whose history is a `Replay`
of the run projects to it (`SelectedRun.project`, SelectedExecution.lean;
`EventsOK` alone does not give the `Replay`); that the runs of a real
execution are realized by such selected executions is open
(RUNTIME-COVERAGE, STATUS.md).

What a match supplies, for the call (thread `C.tid`, one incarnation):
- each cut's counts as witness modifications: each live address's
  allocation at each cut (`birth`, its lifetime `⟨a, birth k a⟩`), kept
  across a block where the address is live on both sides, and the
  modification current there (`modAt`), of the cut's count, not moving
  back across a block;
- between two frozen counts, a block's at most one write
  (`frozenWrites`): a drop or an unchecked increment leaves a frozen count
  unchanged (`RC.decRefCold`'s never-freed arm, `RC.incRefN`'s stuck arm),
  so a block's write there is its one RMW (a landing or a release's
  commit); a block between shared,
  unfrozen counts may make several (a whole drop's cascade), and is not
  constrained;
- each call check's record (`record`): its actor, lifetime and amount, its
  test's source of the observed count; each call landing's record: its
  RMW the modification after the pre-cut's, current at the post-cut; a
  check and the call's next own step, its landing, one record; a check
  with no later own step not landed before any later cut's modification;
- with the extension `CallWitnessMatchGet` (GETWIN-2), the call's get's
  test and landing (`getCheck`, `getLand`): their records the call's
  actor's, with lifetime and amount, the landing's RMW the modification
  after the pre-cut's, current at the post-cut; the test and its landing
  one record (`getPair`), an unlanded test's record not landed early
  (`getExitOpen`). The results below take
  `CallWitnessMatch` only; the producers (`toCallWitnessMatchGet`,
  SizedHeadroom.lean) give the extension.

The labels stay a model-edge attribution: the match orders nothing in the
actor's program order (the witness's own laws, `Coherent` and
`oneOpenCheck`, do), and a check may read a modification older than its
cut's (its source need not be the pre-cut's modification, nor its RMW's
predecessor). Environment checks stay existential; failed tests and
zero-size calls have no record.

Proved:
- `Replay.callCheckReadsFrom`: a call check's observed count is the
  count of its record's source, a modification of its lifetime that
  `Coherent` admits (it passes);
- `Replay.callLandWritesFrom`: a call landing is its record's RMW, its
  predecessor and itself the counts at the cuts either side;
- `Replay.callCheckLand`: a check and its landing are one record, the
  source before the RMW;
- `Replay.callCheckOpenAtExit`: a check open at the end lands, if at all,
  after every later cut's modification;
- `CallWitnessMatch.frozen_between`, `CallWitnessMatch.episode_between`:
  a count frozen at every cut from `lo` to `hi` keeps its lifetime, and
  every modification from the one current at `lo` to the one current at
  `hi` is frozen, all in one witness episode: no thaw between the cuts
  (by induction over the blocks, each adding at most its one write, the
  post-cut's, of a frozen count);
- `Replay.callLandings_frozen_stretch`: with `Coherent` and
  `oneOpenCheck`, the call does not land twice on one count frozen at
  every cut between the landings (`ActorWitness.atMostOneLandingPerEpisode`).

Nothing here is trusted (docs/TRUST.md's coverage block lists
`CallWitnessMatch`, its `actor` and `life`, `CallWitnessMatchGet`, and
`FrozenCuts`).
-/

@[expose] public section

namespace LeanObjectModel
namespace EpisodeReplay

open ActorWitness

/-- **A replay and a witness matched on the call** (not trusted: a
premise, proved where it is used, the module docstring): the call's
incarnation (the actor `⟨C.tid, incarnation⟩`); each address's
allocation at each cut (its lifetime `⟨a, birth k a⟩`), kept across a
block where it is live both sides, and the modification current at each
cut, of the cut's count; across each block the current modification not
moving back, and, between two frozen counts, at most one write
(`frozenWrites`); each call check's and landing's record.

`frozenWrites` asks a block whose counts before and after are frozen to
make at most one write to that count: its post-cut's modification at most
one past its pre-cut's. Only frozen endpoints are constrained: a whole
drop (`PrimX.decRef`, `PrimX.decRefCold`) may write a surviving shared,
unfrozen count once per slot of the freed objects, several writes in one
block. At a frozen count no drop writes (`RC.decRefCold`'s never-freed
arm, `rc ≤ LEAN_RC_STICKY_DROP`, leaves the count) and no unchecked
increment does (`RC.incRefN`'s last arm, the count not unstuck), so a
whole drop's cascade, a whole copy (`PrimX.copyArray`, `PrimX.arrayEnsure`:
the exclusive branch, `rc = 1`, moves its slots with no increment; the
nonexclusive branch's guard excludes unfrozen shared elements,
`GState.SharedLive`, and a frozen element's increment is a no-op by
`RC.incRefN` itself) and a checked add's failed test write nothing there.
A write at a frozen count is one runtime RMW per block (`CallImage`,
`EnvImage`): a checked add's landing (`CheckedLand`, `RawLand`), an
acquisition's or a get's commit (`PendStepX.commit`, `getCommit`), or an
already-checked release's commit (`PendStepX.relCommit`, the deletion scan's
`scanCommit`, a cleanup's spend); a zero-size call's `fetch_sub(0)` keeps
the count (a stutter of the replay's count), one RMW at most, whether or
not a witness records it (RUNTIME-COVERAGE, STATUS.md). One `CheckedLand` may be modelled
through several internal count updates (a pass and a corrective skip),
but it is one `fetch_sub`, one modification. A wrapping write cannot sit
between frozen endpoints: a well-formed ticket subtracts at most
`LEAN_RC_INC_MAX` from a shared count, above `LEAN_RC_STUCK_ST =
INT_MIN + LEAN_RC_INC_MAX`, so it does not underflow, and a release's
commit raises a negative count. -/
structure CallWitnessMatch (C : Context) (h : History) (w : C11Witness) where
  /-- The call's incarnation. -/
  incarnation : Nat
  /-- The allocation of an address at a cut. -/
  birth : Nat → Nat → Nat
  /-- The modification of an address's lifetime current at a cut. -/
  modAt : Nat → Nat → Nat
  /-- The witness record of a call check or landing block. -/
  record : Nat → Nat
  cut : ∀ (k : Nat) (x : Snapshot) (a : Nat) (v : Cell), h.cuts[k]? = some x →
    x.live a = some v → ∃ m, (w.mo ⟨a, birth k a⟩)[modAt k a]? = some m ∧ m.rc = v.rc
  sameLife : ∀ (k : Nat) (x : Snapshot) (b : Block) (a : Nat) (u v : Cell),
    h.cuts[k]? = some x → h.blocks[k]? = some b → x.live a = some u → b.post.live a = some v →
    birth (k + 1) a = birth k a
  modMono : ∀ (k : Nat) (x : Snapshot) (b : Block) (a : Nat) (u v : Cell),
    h.cuts[k]? = some x → h.blocks[k]? = some b → x.live a = some u → b.post.live a = some v →
    modAt k a ≤ modAt (k + 1) a
  frozenWrites : ∀ (k : Nat) (x : Snapshot) (b : Block) (a : Nat) (u v : Cell),
    h.cuts[k]? = some x → h.blocks[k]? = some b → x.live a = some u → b.post.live a = some v →
    Frozen u.rc → Frozen v.rc → modAt (k + 1) a ≤ modAt k a + 1
  check : ∀ (j : Nat) (b : Block) (r : Int) (t : Ticket), h.blocks[j]? = some b →
    b.call = some (.check r) → b.motion = .opens t →
    ∃ c src, w.checks[record j]? = some c ∧ c.actor = ⟨C.tid, incarnation⟩ ∧
      c.target = ⟨t.target, birth j t.target⟩ ∧
      c.amount = t.amount ∧ (w.mo c.target)[c.source]? = some src ∧ src.rc = r
  land : ∀ (l : Nat) (b : Block) (t : Ticket), h.blocks[l]? = some b →
    b.call = some .land → b.motion = .lands t →
    ∃ c p, w.checks[record l]? = some c ∧ c.actor = ⟨C.tid, incarnation⟩ ∧
      c.target = ⟨t.target, birth l t.target⟩ ∧
      c.amount = t.amount ∧ c.land = some (p, modAt (l + 1) t.target) ∧
      modAt l t.target + 1 = modAt (l + 1) t.target
  pair : ∀ (j l : Nat) (bj bl : Block) (r : Int), j < l → h.blocks[j]? = some bj →
    bj.call = some (.check r) → h.blocks[l]? = some bl → bl.call = some .land →
    (∀ (k : Nat) (bk : Block), j < k → k < l → h.blocks[k]? = some bk → bk.call = none) →
    record l = record j
  exitOpen : ∀ (j : Nat) (b : Block) (r : Int) (t : Ticket) (c : CheckedAdd) (p m : Nat),
    h.blocks[j]? = some b → b.call = some (.check r) → b.motion = .opens t →
    (∀ (k : Nat) (bk : Block), j < k → h.blocks[k]? = some bk → bk.call = none) →
    w.checks[record j]? = some c → c.land = some (p, m) →
    ∀ (k : Nat) (x : Snapshot) (v : Cell), j < k → h.cuts[k]? = some x →
      x.live t.target = some v → (⟨t.target, birth k t.target⟩ : Lifetime) = c.target →
      modAt k t.target < m

/-- The call's actor. -/
def CallWitnessMatch.actor {C : Context} {h : History} {w : C11Witness}
    (link : CallWitnessMatch C h w) : ActorId :=
  ⟨C.tid, link.incarnation⟩

/-- An address's lifetime at a cut. -/
def CallWitnessMatch.life {C : Context} {h : History} {w : C11Witness}
    (link : CallWitnessMatch C h w) (k a : Nat) : Lifetime :=
  ⟨a, link.birth k a⟩

/-- **A match with the call's get** (not trusted: a premise, like
`CallWitnessMatch`, GETWIN-2): the call's get's test (a block with
`.getCheck`, opening a ticket) and landing (`.getLand`) recorded as the
call's actor's checked add (`record`), of the ticket's lifetime and
amount, the landing's RMW the modification after the pre-cut's, current
at the post-cut; the test and the call's next own step, the landing, one
record (`getPair`), and a test with no later own step not landed before
any later cut's modification (`getExitOpen`), as `pair` and `exitOpen`
give for a call check. A get's increment in its window is then one checked
add of the call's own, not another thread's nor two. The test's record
carries no source clause: the `.getCheck` label records no observed count.
No result in this file uses these fields: the consumers take
`CallWitnessMatch`, the producers give this. -/
structure CallWitnessMatchGet (C : Context) (h : History) (w : C11Witness)
    extends CallWitnessMatch C h w where
  getCheck : ∀ (j : Nat) (b : Block) (t : Ticket), h.blocks[j]? = some b →
    b.call = some .getCheck → b.motion = .opens t →
    ∃ c, w.checks[record j]? = some c ∧ c.actor = ⟨C.tid, incarnation⟩ ∧
      c.target = ⟨t.target, birth j t.target⟩ ∧ c.amount = t.amount
  getLand : ∀ (l : Nat) (b : Block) (t : Ticket), h.blocks[l]? = some b →
    b.call = some .getLand → b.motion = .lands t →
    ∃ c p, w.checks[record l]? = some c ∧ c.actor = ⟨C.tid, incarnation⟩ ∧
      c.target = ⟨t.target, birth l t.target⟩ ∧
      c.amount = t.amount ∧ c.land = some (p, modAt (l + 1) t.target) ∧
      modAt l t.target + 1 = modAt (l + 1) t.target
  getPair : ∀ (j l : Nat) (bj bl : Block), j < l → h.blocks[j]? = some bj →
    bj.call = some .getCheck → h.blocks[l]? = some bl → bl.call = some .getLand →
    (∀ (k : Nat) (bk : Block), j < k → k < l → h.blocks[k]? = some bk → bk.call = none) →
    record l = record j
  getExitOpen : ∀ (j : Nat) (b : Block) (t : Ticket) (c : CheckedAdd) (p m : Nat),
    h.blocks[j]? = some b → b.call = some .getCheck → b.motion = .opens t →
    (∀ (k : Nat) (bk : Block), j < k → h.blocks[k]? = some bk → bk.call = none) →
    w.checks[record j]? = some c → c.land = some (p, m) →
    ∀ (k : Nat) (x : Snapshot) (v : Cell), j < k → h.cuts[k]? = some x →
      x.live t.target = some v → (⟨t.target, birth k t.target⟩ : Lifetime) = c.target →
      modAt k t.target < m

/-! ## The call's blocks in a replay -/

theorem History.cut_of_block {h : History} {k : Nat} {b : Block} (hb : h.blocks[k]? = some b) :
    ∃ x, h.cuts[k]? = some x :=
  History.cut_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hb).1)

theorem History.post_cut {h : History} {k : Nat} {b : Block} (hb : h.blocks[k]? = some b) :
    h.cuts[k + 1]? = some b.post := by
  rw [History.cuts_getElem_succ, hb]; rfl

theorem History.block_of_cut {h : History} {k : Nat} {y : Snapshot} (hy : h.cuts[k + 1]? = some y) :
    ∃ b, h.blocks[k]? = some b ∧ b.post = y := by
  rw [History.cuts_getElem_succ] at hy
  cases hb : h.blocks[k]? with
  | none => rw [hb] at hy; cases hy
  | some b => rw [hb] at hy; cases hy; exact ⟨b, rfl, rfl⟩

/-- A call block of a replay: its cut, its step, its edge. -/
theorem Replay.callImage {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C h W s tr) {k : Nat} {b : Block} {l : CallLabel}
    (hb : h.blocks[k]? = some b) (hl : b.call = some l) :
    ∃ x st, h.cuts[k]? = some x ∧ tr[k]? = some st ∧
      CallImage C (GRunS.endW W s (tr.take k)) x (RunStep.last s (tr.take k)) st b.motion l := by
  obtain ⟨x, hx⟩ := History.cut_of_block hb
  have hk : k < tr.length := by
    rw [← hr.2.1]; exact (List.getElem?_eq_some_iff.mp hb).1
  refine ⟨x, tr[k], hx, List.getElem?_eq_getElem hk, ?_⟩
  have := (hr.2.2.2.2 k x b tr[k] hx hb (List.getElem?_eq_getElem hk)).2
  rw [hl] at this
  exact this

/-- A call check block opens a ticket of the call's, its observed count
passing. -/
theorem Replay.check_opens {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C h W s tr) {j : Nat} {b : Block} {r : Int}
    (hb : h.blocks[j]? = some b) (hl : b.call = some (.check r)) :
    ∃ t, b.motion = .opens t ∧ t.ofCall C.tid ∧ isUnstuckMt r = true := by
  obtain ⟨x, st, -, -, hi⟩ := hr.callImage hb hl
  revert hi
  cases b.motion with
  | opens t => exact fun hi => ⟨t, rfl, hi.2.1, hi.2.2.2.1⟩
  | ordinary => exact fun hi => hi.2.elim
  | lands t => exact fun hi => hi.2.elim

/-- A call landing block lands a ticket of the call's on a count live
either side. -/
theorem Replay.land_lands {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C h W s tr) {l : Nat} {b : Block}
    (hb : h.blocks[l]? = some b) (hl : b.call = some .land) :
    ∃ t x u v, b.motion = .lands t ∧ t.ofCall C.tid ∧ h.cuts[l]? = some x ∧
      x.live t.target = some u ∧ b.post.live t.target = some v := by
  obtain ⟨x, st, hx, -, hi⟩ := hr.callImage hb hl
  have hrep := hr.1.2.2 l x b hx hb
  revert hi hrep
  cases b.motion with
  | lands t =>
    intro hi hrep
    obtain ⟨-, -, u, v, hu, hv⟩ := hrep.1
    exact ⟨t, x, u, v, rfl, hi.2.1, hx, hu, hv⟩
  | ordinary => exact fun hi => hi.2.elim
  | opens t => exact fun hi => hi.2.elim

/-! ## What a match gives -/

/-- **A call check reads from the witness**: its observed count is the
count of its record's source, a modification of its lifetime, and passes. -/
theorem Replay.callCheckReadsFrom {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} {w : C11Witness}
    (hr : Replay C h W s tr) (link : CallWitnessMatch C h w) (hc : Coherent w)
    {j : Nat} {b : Block} {r : Int}
    (hb : h.blocks[j]? = some b) (hl : b.call = some (.check r)) :
    ∃ t c src,
      b.motion = .opens t ∧ t.ofCall C.tid ∧
      w.checks[link.record j]? = some c ∧
      c.actor = link.actor ∧ c.amount = t.amount ∧
      c.target.addr = t.target ∧ link.life j t.target = c.target ∧
      (w.mo c.target)[c.source]? = some src ∧
      src.rc = r ∧ isUnstuckMt src.rc = true := by
  obtain ⟨t, hm, ho, hu⟩ := hr.check_opens hb hl
  obtain ⟨c, src, hc', ha, ht, hn, hs, hrc⟩ := link.check j b r t hb hl hm
  have hu' : isUnstuckMt src.rc = true := by
    obtain ⟨-, -, ⟨w', hw', hwu⟩, -⟩ := hc c (List.mem_of_getElem? hc')
    rw [hs] at hw'; cases hw'; exact hwu
  exact ⟨t, c, src, hm, ho, hc', ha, hn, by rw [ht], ht.symm, hs, hrc, hu'⟩

/-- **A call landing writes the witness**: it is its record's RMW, its
predecessor the pre-cut's count and itself the post-cut's. -/
theorem Replay.callLandWritesFrom {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} {w : C11Witness}
    (hr : Replay C h W s tr) (link : CallWitnessMatch C h w) (hc : Coherent w)
    {l : Nat} {b : Block} (hb : h.blocks[l]? = some b) (hl : b.call = some .land) :
    ∃ t x u v c p before after,
      b.motion = .lands t ∧ t.ofCall C.tid ∧ h.cuts[l]? = some x ∧
      x.live t.target = some u ∧ b.post.live t.target = some v ∧
      w.checks[link.record l]? = some c ∧ c.actor = link.actor ∧ c.amount = t.amount ∧
      link.life l t.target = c.target ∧ link.life (l + 1) t.target = c.target ∧
      c.land = some (p, link.modAt (l + 1) t.target) ∧
      link.modAt l t.target + 1 = link.modAt (l + 1) t.target ∧
      (w.mo c.target)[link.modAt l t.target]? = some before ∧ before.rc = u.rc ∧
      (w.mo c.target)[link.modAt (l + 1) t.target]? = some after ∧ after.rc = v.rc ∧
      after.writer = some (link.actor, p) ∧
      after.rc = wrap32 (before.rc - (t.amount : Int)) := by
  obtain ⟨t, x, u, v, hm, ho, hx, hu, hv⟩ := hr.land_lands hb hl
  obtain ⟨c, p, hc', ha, ht, hn, hland, hsucc⟩ := link.land l b t hb hl hm
  have hbirth := link.sameLife l x b t.target u v hx hb hu hv
  have hlife : link.life (l + 1) t.target = link.life l t.target := by
    simp only [CallWitnessMatch.life, hbirth]
  obtain ⟨mb, hmb, hmbr⟩ := link.cut l x t.target u hx hu
  obtain ⟨ma, hma, hmar⟩ := link.cut (l + 1) b.post t.target v (History.post_cut hb) hv
  obtain ⟨-, -, -, -, hcl⟩ := hc c (List.mem_of_getElem? hc')
  obtain ⟨-, -, before, after, hbef, haft, hwr, hsub⟩ := hcl p _ hland
  rw [hbirth, ← ht] at hma
  rw [← ht] at hmb
  rw [hma] at haft; cases haft
  rw [show link.modAt (l + 1) t.target - 1 = link.modAt l t.target by omega, hmb] at hbef
  cases hbef
  refine ⟨t, x, u, v, c, p, mb, ma, hm, ho, hx, hu, hv, hc', ha, hn, ht.symm,
    hlife.trans ht.symm, hland, hsucc, hmb, hmbr, hma, hmar, by rw [hwr, ha]; rfl, by rw [hsub, hn]⟩

/-- **A check and its landing are one record**: the call's next own step
after a check, its landing, has the check's record, whose source comes
before its RMW. -/
theorem Replay.callCheckLand {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} {w : C11Witness}
    (hr : Replay C h W s tr) (link : CallWitnessMatch C h w) (hc : Coherent w)
    {j l : Nat} {bj bl : Block} {r : Int} (hjl : j < l)
    (hbj : h.blocks[j]? = some bj) (hlj : bj.call = some (.check r))
    (hbl : h.blocks[l]? = some bl) (hll : bl.call = some .land)
    (hbetween : ∀ (k : Nat) (bk : Block), j < k → k < l → h.blocks[k]? = some bk → bk.call = none) :
    ∃ c src p, w.checks[link.record j]? = some c ∧ link.record l = link.record j ∧
      (w.mo c.target)[c.source]? = some src ∧ src.rc = r ∧
      c.land = some (p, link.modAt (l + 1) (c.target.addr)) ∧
      c.source < link.modAt (l + 1) c.target.addr := by
  obtain ⟨t, c, src, -, -, hc', -, -, haddr, -, hs, hrc, -⟩ :=
    hr.callCheckReadsFrom link hc hbj hlj
  have hpair := link.pair j l bj bl r hjl hbj hlj hbl hll hbetween
  obtain ⟨t', -, -, -, c', p, -, -, -, -, -, -, -, hc'', -, -, h9, -, hland, -, -, -, -, -, -, -⟩ :=
    hr.callLandWritesFrom link hc hbl hll
  rw [hpair, hc'] at hc''
  cases hc''
  have ha : c.target.addr = t'.target := by rw [← h9]; rfl
  rw [← ha] at hland
  obtain ⟨-, -, -, -, hcl⟩ := hc c (List.mem_of_getElem? hc')
  obtain ⟨-, hlt, -⟩ := hcl p _ hland
  exact ⟨c, src, p, hc', hpair, hs, hrc, hland, hlt⟩

/-- **A check open at the end**: with no later own step, its record's
landing, if any, comes after every later cut's modification of its
lifetime. -/
theorem Replay.callCheckOpenAtExit {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} {w : C11Witness}
    (hr : Replay C h W s tr) (link : CallWitnessMatch C h w) (hc : Coherent w)
    {j : Nat} {b : Block} {r : Int}
    (hb : h.blocks[j]? = some b) (hl : b.call = some (.check r))
    (hlast : ∀ (k : Nat) (bk : Block), j < k → h.blocks[k]? = some bk → bk.call = none) :
    ∃ t c src, b.motion = .opens t ∧ w.checks[link.record j]? = some c ∧
      (w.mo c.target)[c.source]? = some src ∧ src.rc = r ∧
      ∀ p m, c.land = some (p, m) →
        ∀ (k : Nat) (x : Snapshot) (v : Cell), j < k → h.cuts[k]? = some x →
          x.live t.target = some v → link.life k t.target = c.target →
          link.modAt k t.target < m := by
  obtain ⟨t, c, src, hm, -, hc', -, -, -, -, hs, hrc, -⟩ := hr.callCheckReadsFrom link hc hb hl
  exact ⟨t, c, src, hm, hc', hs, hrc, fun p m hland =>
    link.exitOpen j b r t c p m hb hl hm hlast hc' hland⟩

/-! ## A frozen stretch of cuts is within one witness episode -/

/-- **An address frozen at every cut from `lo` to `hi`** (not trusted). -/
def FrozenCuts (h : History) (a lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k ≤ hi → ∃ x v, h.cuts[k]? = some x ∧ x.live a = some v ∧ Frozen v.rc

theorem FrozenCuts.mono {h : History} {a lo hi hi' : Nat} (hf : FrozenCuts h a lo hi) (hle : hi' ≤ hi) :
    FrozenCuts h a lo hi' :=
  fun k h1 h2 => hf k h1 (Nat.le_trans h2 hle)

theorem CallWitnessMatch.frozen_between_aux {C : Context} {h : History} {w : C11Witness}
    (link : CallWitnessMatch C h w) {a lo : Nat} :
    ∀ d, FrozenCuts h a lo (lo + d) →
      link.birth (lo + d) a = link.birth lo a ∧ link.modAt lo a ≤ link.modAt (lo + d) a ∧
      ∀ i, link.modAt lo a ≤ i → i ≤ link.modAt (lo + d) a → frozenAt w (link.life lo a) i
  | 0, hf => by
    obtain ⟨x, v, hx, hv, hfz⟩ := hf lo (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨m, hm, hmr⟩ := link.cut lo x a v hx hv
    refine ⟨rfl, Nat.le_refl _, fun i h1 h2 => ?_⟩
    obtain rfl : i = link.modAt lo a := by simp at h2; omega
    exact ⟨m, hm, by rw [hmr]; exact hfz⟩
  | d + 1, hf => by
    obtain ⟨hb, hmo, hfr⟩ := link.frozen_between_aux d (hf.mono (by omega))
    obtain ⟨x, u, hx, hu, hfu⟩ := hf (lo + d) (by omega) (by omega)
    obtain ⟨y, v, hy, hv, hfv⟩ := hf (lo + d + 1) (by omega) (by omega)
    obtain ⟨b, hbk, rfl⟩ := History.block_of_cut hy
    have hs := link.sameLife (lo + d) x b a u v hx hbk hu hv
    have hm := link.modMono (lo + d) x b a u v hx hbk hu hv
    have hw := link.frozenWrites (lo + d) x b a u v hx hbk hu hv hfu hfv
    obtain ⟨m, hmm, hmr⟩ := link.cut (lo + d + 1) b.post a v hy hv
    refine ⟨by rw [← Nat.add_assoc, hs, hb], by rw [← Nat.add_assoc]; omega, fun i h1 h2 => ?_⟩
    rw [← Nat.add_assoc] at h2
    by_cases hi : i ≤ link.modAt (lo + d) a
    · exact hfr i h1 hi
    · obtain rfl : i = link.modAt (lo + d + 1) a := by omega
      refine ⟨m, ?_, by rw [hmr]; exact hfv⟩
      have e : link.life lo a = ⟨a, link.birth (lo + d + 1) a⟩ := by
        simp only [CallWitnessMatch.life, hs, hb]
      rw [e]; exact hmm

/-- **No thaw between frozen cuts**: an address frozen at every cut from
`lo` to `hi` keeps its lifetime, its current modification does not move
back, and every modification of the lifetime from the one current at
`lo` to the one current at `hi` is frozen. -/
theorem CallWitnessMatch.frozen_between {C : Context} {h : History} {w : C11Witness}
    (link : CallWitnessMatch C h w) {a lo hi : Nat} (hle : lo ≤ hi) (hf : FrozenCuts h a lo hi) :
    link.life hi a = link.life lo a ∧ link.modAt lo a ≤ link.modAt hi a ∧
      ∀ i, link.modAt lo a ≤ i → i ≤ link.modAt hi a → frozenAt w (link.life lo a) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hb, hm, hfr⟩ := link.frozen_between_aux d hf
  exact ⟨by simp only [CallWitnessMatch.life, hb], hm, hfr⟩

/-- A frozen modification starts an episode at or before it. -/
theorem exists_episode {w : C11Witness} {o : Lifetime} :
    ∀ k, frozenAt w o k → ∃ e, InEpisode w o e k
  | 0, hk => ⟨0, Nat.le_refl _, .inl rfl, fun j _ hj => by
      obtain rfl : j = 0 := by omega
      exact hk⟩
  | k + 1, hk => by
    by_cases hp : frozenAt w o k
    · obtain ⟨e, he, hs, hall⟩ := exists_episode k hp
      refine ⟨e, by omega, hs, fun j h1 h2 => ?_⟩
      by_cases hj : j ≤ k
      · exact hall j h1 hj
      · obtain rfl : j = k + 1 := by omega
        exact hk
    · refine ⟨k + 1, Nat.le_refl _, .inr (by simpa using hp), fun j h1 h2 => ?_⟩
      obtain rfl : j = k + 1 := by omega
      exact hk

/-- **The frozen stretch within one witness episode**: an address frozen
at every cut from `lo` to `hi` has, in its lifetime at `lo`, an episode
from some `e` at or before the modification current at `lo` that reaches
the one current at `hi`. -/
theorem CallWitnessMatch.episode_between {C : Context} {h : History} {w : C11Witness}
    (link : CallWitnessMatch C h w) {a lo hi : Nat} (hle : lo ≤ hi) (hf : FrozenCuts h a lo hi) :
    ∃ e, e ≤ link.modAt lo a ∧ InEpisode w (link.life lo a) e (link.modAt lo a) ∧
      InEpisode w (link.life lo a) e (link.modAt hi a) := by
  obtain ⟨-, hm, hfr⟩ := link.frozen_between hle hf
  obtain ⟨e, he, hs, hall⟩ := exists_episode _ (hfr _ (Nat.le_refl _) hm)
  refine ⟨e, he, ⟨he, hs, hall⟩, ⟨Nat.le_trans he hm, hs, fun j h1 h2 => ?_⟩⟩
  by_cases hj : j ≤ link.modAt lo a
  · exact hall j h1 hj
  · exact hfr j (by omega) h2

/-- **The call lands at most once in a frozen stretch** (`Coherent`,
`oneOpenCheck`): two call landings on one address, frozen at every cut
from the first landing's post-cut to the second's pre-cut, are
impossible. Both landings charge the witness episode of the stretch
(`episode_between`): the first's RMW is the modification current at its
post-cut, in it; the second's is the one after its pre-cut's, in it or
leaving it. `ActorWitness.atMostOneLandingPerEpisode` makes their records
one, so their RMWs one modification, but the first comes before the
second. -/
theorem Replay.callLandings_frozen_stretch {C : Context} {h : History} {W : List Nat}
    {s : RunState} {tr : List RunStep} {w : C11Witness}
    (hr : Replay C h W s tr) (link : CallWitnessMatch C h w)
    (hc : Coherent w) (ho : oneOpenCheck w)
    {l₁ l₂ a : Nat} {b₁ b₂ : Block} {t₁ t₂ : Ticket}
    (h₁ : h.blocks[l₁]? = some b₁) (h₂ : h.blocks[l₂]? = some b₂)
    (c₁ : b₁.call = some .land) (c₂ : b₂.call = some .land)
    (m₁ : b₁.motion = .lands t₁) (m₂ : b₂.motion = .lands t₂)
    (a₁ : t₁.target = a) (a₂ : t₂.target = a)
    (hlt : l₁ < l₂) (hf : FrozenCuts h a (l₁ + 1) l₂) : False := by
  subst a₁
  obtain ⟨x₁, p₁, hx₁, hact₁, htg₁, -, hland₁, -⟩ := link.land l₁ b₁ t₁ h₁ c₁ m₁
  obtain ⟨y, p₂, hy, hact₂, htg₂, -, hland₂, hsucc₂⟩ := link.land l₂ b₂ t₂ h₂ c₂ m₂
  rw [a₂] at htg₂ hland₂ hsucc₂
  -- the lifetime is kept across the first landing
  obtain ⟨t, x, u, v, hm, -, hx, hu, hv⟩ := hr.land_lands h₁ c₁
  have e₁ : t = t₁ := Move.lands.inj (hm.symm.trans m₁)
  rw [e₁] at hu hv
  have hs₁ := link.sameLife l₁ x b₁ t₁.target u v hx h₁ hu hv
  -- and across the second
  obtain ⟨t', x', u', v', hm', -, hx', hu', hv'⟩ := hr.land_lands h₂ c₂
  have e₂ : t' = t₂ := Move.lands.inj (hm'.symm.trans m₂)
  rw [e₂, a₂] at hu' hv'
  have hs₂ := link.sameLife l₂ x' b₂ t₁.target u' v' hx' h₂ hu' hv'
  -- the stretch
  obtain ⟨hlife, hmo, -⟩ := link.frozen_between (show l₁ + 1 ≤ l₂ by omega) hf
  obtain ⟨e, -, he₁, he₂⟩ := link.episode_between (show l₁ + 1 ≤ l₂ by omega) hf
  have hb : link.birth l₂ t₁.target = link.birth l₁ t₁.target := by
    have := congrArg Lifetime.birth hlife
    simp only [CallWitnessMatch.life] at this
    rw [this, hs₁]
  have ho₁ : link.life (l₁ + 1) t₁.target = x₁.target := by
    rw [htg₁]; simp only [CallWitnessMatch.life, hs₁]
  have ht : x₁.target = y.target := by rw [htg₁, htg₂, hb]
  -- the second landing's RMW is a modification of the lifetime
  obtain ⟨m, hmm, -⟩ := link.cut (l₂ + 1) b₂.post t₁.target v' (History.post_cut h₂) hv'
  rw [hs₂, hb] at hmm
  have hlen : link.modAt (l₂ + 1) t₁.target < (w.mo y.target).length := by
    rw [← ht, htg₁]; exact (List.getElem?_eq_some_iff.mp hmm).1
  have hk : Charges w x₁.target e (link.modAt (l₁ + 1) t₁.target) := by
    rw [← ho₁]; exact .inl he₁
  have hl : Charges w y.target e (link.modAt (l₂ + 1) t₁.target) := by
    refine .inr ⟨by omega, hlen, ?_⟩
    rw [← ht, ← ho₁, show link.modAt (l₂ + 1) t₁.target - 1 = link.modAt l₂ t₁.target by omega]
    exact he₂
  have hij := atMostOneLandingPerEpisode hc ho hx₁ hy (by rw [hact₁, hact₂]) ht hland₁ hland₂ hk hl
  rw [hij, hy] at hx₁
  cases hx₁
  rw [hland₁] at hland₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hland₂
  have := hland₂.2
  omega

end EpisodeReplay
end LeanObjectModel
