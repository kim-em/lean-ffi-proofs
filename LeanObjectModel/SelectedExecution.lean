/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.SizedHeadroom

/-!
# A selected execution projected to its matches (SELECTED-EXECUTION)

`TicketWitnessMatch C h w` and `CallWitnessMatch C h w` relate one count
history to one witness, as premises proved where they are used. This
file gives the in-model producer: an execution's events, attributed and
placed in the history's blocks (`SelectedRun`), satisfying local
validity conditions (`EventsOK`), project to both matches
(`SelectedRun.ticketMatch` from `CountReplay`, `SelectedRun.project` from
`Replay`, through `TicketWitnessMatch.toCallWitnessMatch`), and to their
extensions with the call's get (`SelectedRun.ticketMatchGet`,
`SelectedRun.callMatchGet`, GETWIN-2), whose bases are those matches.

A selected run is a count history, a witness (each lifetime's
modifications in modification order, the passed checked adds) and what
neither records: where each modification happens (`site`: before the
entry cut, in a block, or after the last cut), the actor of each block
(`actorAt`), a program position of each actor at each cut at which its
tickets open there are all open (`positionAt`: not its program's
progress, only the point where `oneOpenCheck` applies), the call's
incarnation, each address's allocation and
current modification at each cut (`birth`, `modAt`), and each open
ticket's record (`index`, per cut). The attributions are the input's:
the projection keeps them (`ticketMatch_index` and the others, by
definition).

The validity conditions, each needed (a test run fails each alone).
Some parts only keep the annotation consistent with the history and are
unused by the projection (the block sites' bound in `current`, the sites of a fresh
allocation's modifications in `freshLife`, a ticket's source seen in
`openTicket`, `ownActor`'s environment direction and its RMWs). They are:
- the witness laws, `Coherent` and `oneOpenCheck` (`coherent`, `oneOpen`);
- each live count's current modification of its value, the
  modifications seen at the cut exactly those up to it, and each of its
  modifications in a block one of the history's (`current`);
- an address's allocation kept across a block where it is live both
  sides (`sameLife`), and after a gap fresh, its modifications but the
  first (by index) not seen before the block that adopts it
  (`freshLife`; for an allocation adopted after its raw writes the first
  is its initialization, `AllocStep.init`, which the realization must
  list first; an object live otherwise, a compacted region's, has none);
- at most one modification in a block between two frozen counts
  (`frozenBlock`);
- each open ticket's record: its lifetime, amount, a stale check's
  thread, the call's incarnation for the call's ticket, its source seen
  at the cut, its test at or
  before its actor's position and its landing, if recorded, at or after
  it and not yet seen (`openTicket`); distinct open tickets at one cut
  distinct records (`openInjective`); the record kept while the ticket
  stays open (`keep`);
- the call's blocks, and only they, the call's incarnation's, and each
  checked add's RMW in a block its block's actor's (`ownActor`); each
  opening's record of the block's actor and the pre-cut's lifetime, a
  call check's observed count its source's (`opening`); each landing's record of the
  block's actor, its RMW a modification in the block and the block's only
  one on the lifetime (`landing`).

**Not a characterization of runtime executions.** `EventsOK` is what
the projection needs plus the local consistency listed above; it does
not check everything a selected run of a real execution satisfies. It
does not order an actor's events across blocks by program order, keep
an actor with an open ticket out of other blocks (only the call's, by
`CallImage` on replays), keep environment blocks off the call's thread
ID at other incarnations, require a writer-tagged modification in a
block to be that block's landing, bound the counts of modifications
current at no cut, confine a lifetime's modifications to its
allocation's span, bound block sites of lifetimes live at no cut, or
see an opening's source at its pre-cut. A selected run produced from a
real execution has all of these by construction; that production, and
so these properties, are RUNTIME-COVERAGE's.

**This is the in-model step only.** `EventsOK` is a condition on the
input; nothing here shows that a real execution of the runtime is
realized by some selected run satisfying it. `GRunS.Seq` admits more
runs than the matched replays: `tr₂` is a `GRunS.Seq` run with no
replay matched to a coherent, one-open-check witness
(`tr₂_seq_no_matched_replay`, tests/LeanObjectModelTests/SelectedExecution.lean).
So the step from real executions to selected runs is not a consequence
of the run model; once it holds, `tr₂` is a run of the model that no
runtime execution has, and the run model strictly over-approximates the
runtime. It is RUNTIME-COVERAGE's (STATUS.md), pending Kim's ruling
on its scope.

Nothing here is trusted (docs/TRUST.md's coverage block lists the
definitions).
-/

@[expose] public section

namespace LeanObjectModel
namespace EpisodeReplay

open ActorWitness

/-! ## The selected run -/

/-- **Where a modification happens** (not trusted): before the history's
entry cut, in a block, or after its last cut. -/
inductive EventSite where
  | before
  | block (j : Nat)
  | after

/-- **A site seen at a cut** (not trusted): before the entry, or in a
block before the cut. -/
def EventSite.seen : EventSite → Nat → Prop
  | .before, _ => True
  | .block j, k => j < k
  | .after, _ => False

/-- **An execution's events, attributed** (not trusted: the projection's
input, the module docstring): a count history, a witness, each
modification's site, the call's incarnation, each block's actor, each
actor's program position at each cut, and the per-cut allocation,
current modification and open tickets' records. -/
structure SelectedRun where
  /-- The count history. -/
  history : History
  /-- The witness. -/
  witness : C11Witness
  /-- The site of a lifetime's modification, by its index. -/
  site : Lifetime → Nat → EventSite
  /-- The call's incarnation. -/
  incarnation : Nat
  /-- The actor of a block. -/
  actorAt : Nat → ActorId
  /-- A program position of an actor at a cut at which its tickets open
  there are all open (not its program's progress). -/
  positionAt : Nat → ActorId → Nat
  /-- The allocation of an address at a cut. -/
  birth : Nat → Nat → Nat
  /-- The modification of an address's lifetime current at a cut. -/
  modAt : Nat → Nat → Nat
  /-- The witness record of a ticket open at a cut. -/
  index : Nat → Ticket → Nat

namespace SelectedRun

variable (r : SelectedRun)

/-- An address's lifetime at a cut. -/
def life (k a : Nat) : Lifetime :=
  ⟨a, r.birth k a⟩

/-- An address live at a cut, with its cell. -/
def LiveAt (k a : Nat) (v : Cell) : Prop :=
  ∃ x, r.history.cuts[k]? = some x ∧ x.live a = some v

/-- A ticket open at a cut. -/
def OpenAt (k : Nat) (t : Ticket) : Prop :=
  ∃ x, r.history.cuts[k]? = some x ∧ t ∈ x.opened

/-- A ticket's record at a cut. -/
def CheckAt (k : Nat) (t : Ticket) (c : CheckedAdd) : Prop :=
  r.witness.checks[r.index k t]? = some c

/-- At most one modification of a lifetime in a block. -/
def OneWriteIn (o : Lifetime) (j : Nat) : Prop :=
  ∀ i i', i < (r.witness.mo o).length → i' < (r.witness.mo o).length →
    r.site o i = .block j → r.site o i' = .block j → i = i'

/-! ## The validity conditions -/

/-- **Current modifications** (not trusted): at each live count of each
cut, the current modification of its lifetime has its value; a
modification is seen at the cut exactly when it is at or before the
current one, and one in a block is in one of the history's. -/
def Current : Prop :=
  ∀ k a v, r.LiveAt k a v →
    (∃ m, (r.witness.mo (r.life k a))[r.modAt k a]? = some m ∧ m.rc = v.rc) ∧
    ∀ i, i < (r.witness.mo (r.life k a)).length →
      ((r.site (r.life k a) i).seen k ↔ i ≤ r.modAt k a) ∧
      ∀ j, r.site (r.life k a) i = .block j → j < r.history.blocks.length

/-- **One allocation across a block** (not trusted): an address live
either side of a block keeps its allocation. -/
def SameLife : Prop :=
  ∀ k a u v, r.LiveAt k a u → r.LiveAt (k + 1) a v → r.birth (k + 1) a = r.birth k a

/-- **A fresh allocation after a gap** (not trusted): an address live
after a block before which it was not is a new allocation, distinct from
every earlier cut's, its modifications none seen before the block but its
first, the initialization. A new object's count is written raw, before
the object is adopted and so live at a cut (`AllocStep.init`, then
`AllocStep.adopt`; the call's split copy's destination, OwnStepS.lean),
so the initialization may be seen at the cut before the adopting block;
every later modification is in or after that block. The check is by
index: it exempts the lifetime's first recorded modification, whatever it
is. That the first is the initialization, for an allocation adopted after
its raw writes, is the realization's obligation (RUNTIME-COVERAGE,
STATUS.md); an object that becomes live otherwise (a compacted region's,
loaded whole) has no such write. -/
def FreshLife : Prop :=
  ∀ k a v, r.LiveAt (k + 1) a v → (∃ x, r.history.cuts[k]? = some x ∧ x.live a = none) →
    (∀ j u, j ≤ k → r.LiveAt j a u → r.birth (k + 1) a ≠ r.birth j a) ∧
    ∀ i, 0 < i → i < (r.witness.mo (r.life (k + 1) a)).length →
      ¬ (r.site (r.life (k + 1) a) i).seen k

/-- **One write between frozen counts** (not trusted): a block between
two frozen counts of an address has at most one modification of its
lifetime. -/
def FrozenBlock : Prop :=
  ∀ k a u v, r.LiveAt k a u → r.LiveAt (k + 1) a v → Frozen u.rc → Frozen v.rc →
    r.OneWriteIn (r.life k a) k

/-- **Each open ticket's record** (not trusted): of its lifetime and
amount, a stale check's of its thread, the call's ticket's of the call's
incarnation; its source seen at the cut; its test at or before its actor's position at the cut
(`positionAt`), its landing, if recorded, at or after it and not seen at
the cut. -/
def OpenTicket (C : Context) : Prop :=
  ∀ k t, r.OpenAt k t → ∃ c, r.CheckAt k t c ∧ c.target = r.life k t.target ∧
    c.amount = t.amount ∧ staleTidAgrees t c ∧
    (t.ofCall C.tid → c.actor = ⟨C.tid, r.incarnation⟩) ∧
    (r.site c.target c.source).seen k ∧ c.check ≤ r.positionAt k c.actor ∧
    ∀ p i, c.land = some (p, i) → r.positionAt k c.actor ≤ p ∧ ¬ (r.site c.target i).seen k

/-- **Distinct open tickets, distinct records** (not trusted). -/
def OpenInjective : Prop :=
  ∀ k t u, r.OpenAt k t → r.OpenAt k u → r.index k t = r.index k u → t = u

/-- **A record kept while its ticket is open** (not trusted). -/
def Keep : Prop :=
  ∀ k t, r.OpenAt k t → r.OpenAt (k + 1) t → r.index (k + 1) t = r.index k t

/-- **Each block's actor** (not trusted): a block labelled the call's is
the call's incarnation's, an environment block another actor's; a checked
add's RMW in a block is its actor's. -/
def OwnActor (C : Context) : Prop :=
  ∀ j b, r.history.blocks[j]? = some b →
    (b.call.isSome = true ↔ r.actorAt j = ⟨C.tid, r.incarnation⟩) ∧
    ∀ o i m α p, (r.witness.mo o)[i]? = some m → m.writer = some (α, p) →
      r.site o i = .block j → α = r.actorAt j

/-- **Each opening's record** (not trusted): at its post-cut, of the
pre-cut's lifetime and the block's actor; a call check's observed count
its source's. -/
def Opening : Prop :=
  ∀ j b t, r.history.blocks[j]? = some b → b.motion = .opens t →
    ∃ c, r.CheckAt (j + 1) t c ∧ c.target = r.life j t.target ∧ c.actor = r.actorAt j ∧
      ∀ obs, b.call = some (.check obs) →
        ∃ m, (r.witness.mo c.target)[c.source]? = some m ∧ m.rc = obs

/-- **Each landing's record** (not trusted): at its pre-cut, of the
pre-cut's lifetime and the block's actor, landed, its RMW a modification
in the block and the block's only one on the lifetime. -/
def Landing : Prop :=
  ∀ j b t, r.history.blocks[j]? = some b → b.motion = .lands t →
    ∃ c p i, r.CheckAt j t c ∧ c.target = r.life j t.target ∧ c.actor = r.actorAt j ∧
      c.land = some (p, i) ∧ r.site c.target i = .block j ∧ r.OneWriteIn c.target j

end SelectedRun

/-- **A selected run's validity** (not trusted: a condition on the input,
the module docstring): the witness laws and the conditions above. -/
structure EventsOK (C : Context) (r : SelectedRun) : Prop where
  coherent : Coherent r.witness
  oneOpen : oneOpenCheck r.witness
  current : r.Current
  sameLife : r.SameLife
  freshLife : r.FreshLife
  frozenBlock : r.FrozenBlock
  openTicket : r.OpenTicket C
  openInjective : r.OpenInjective
  keep : r.Keep
  ownActor : r.OwnActor C
  opening : r.Opening
  landing : r.Landing

/-! ## The projection -/

namespace SelectedRun

theorem EventSite.seen_succ {s : EventSite} {k : Nat} (h : s.seen k) : s.seen (k + 1) := by
  cases s with
  | before => trivial
  | block j => exact Nat.lt_succ_of_lt h
  | after => exact h.elim

theorem EventSite.eq_block_of_seen {s : EventSite} {k : Nat} (h1 : s.seen (k + 1))
    (h0 : ¬ s.seen k) : s = .block k := by
  cases s with
  | before => exact (h0 trivial).elim
  | block j =>
    simp only [EventSite.seen] at h0 h1
    rw [show j = k by omega]
  | after => exact h1.elim

variable {r : SelectedRun}

theorem life_succ {k a : Nat} (h : r.birth (k + 1) a = r.birth k a) : r.life (k + 1) a = r.life k a := by
  simp only [life, h]

theorem modAt_lt {k a : Nat} {v : Cell} (hc : r.Current) (hv : r.LiveAt k a v) :
    r.modAt k a < (r.witness.mo (r.life k a)).length := by
  obtain ⟨m, hm, -⟩ := (hc k a v hv).1
  exact (List.getElem?_eq_some_iff.mp hm).1

theorem land_lt {c : CheckedAdd} {n p i : Nat} (hc : Coherent r.witness)
    (hn : r.witness.checks[n]? = some c) (hl : c.land = some (p, i)) :
    i < (r.witness.mo c.target).length := by
  obtain ⟨-, -, _, _, -, ha, -⟩ := (hc c (List.mem_of_getElem? hn)).2.2.2.2 p i hl
  exact (List.getElem?_eq_some_iff.mp ha).1

/-- The modifications after a block's pre-cut's current one, up to its
post-cut's, are in the block. -/
theorem between {k a : Nat} {u v : Cell} (hc : r.Current) (hu : r.LiveAt k a u)
    (hv : r.LiveAt (k + 1) a v) (hs : r.birth (k + 1) a = r.birth k a) {n : Nat}
    (h0 : r.modAt k a < n) (h1 : n ≤ r.modAt (k + 1) a) :
    n < (r.witness.mo (r.life k a)).length ∧ r.site (r.life k a) n = .block k := by
  have hlen := modAt_lt hc hv
  rw [life_succ hs] at hlen
  have hn : n < (r.witness.mo (r.life k a)).length := Nat.lt_of_le_of_lt h1 hlen
  have hs1 := ((hc (k + 1) a v hv).2 n (by rw [life_succ hs]; exact hn)).1.mpr h1
  rw [life_succ hs] at hs1
  have hs0 : ¬ (r.site (r.life k a) n).seen k := fun h =>
    absurd (((hc k a u hu).2 n hn).1.mp h) (Nat.not_le.mpr h0)
  exact ⟨hn, EventSite.eq_block_of_seen hs1 hs0⟩

theorem modMono {k a : Nat} {u v : Cell} (hc : r.Current) (hu : r.LiveAt k a u)
    (hv : r.LiveAt (k + 1) a v) (hs : r.birth (k + 1) a = r.birth k a) :
    r.modAt k a ≤ r.modAt (k + 1) a := by
  have hlen := modAt_lt hc hu
  have hseen := ((hc k a u hu).2 _ hlen).1.mpr (Nat.le_refl _)
  have := ((hc (k + 1) a v hv).2 (r.modAt k a) (by rw [life_succ hs]; exact hlen)).1
  rw [life_succ hs] at this
  exact this.mp (EventSite.seen_succ hseen)

theorem frozenWrites {k a : Nat} {u v : Cell} (hc : r.Current) (hu : r.LiveAt k a u)
    (hv : r.LiveAt (k + 1) a v) (hs : r.birth (k + 1) a = r.birth k a)
    (hone : r.OneWriteIn (r.life k a) k) : r.modAt (k + 1) a ≤ r.modAt k a + 1 := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨h1, s1⟩ := between hc hu hv hs (n := r.modAt k a + 1) (by omega) (by omega)
  obtain ⟨h2, s2⟩ := between hc hu hv hs (n := r.modAt k a + 2) (by omega) (by omega)
  have := hone _ _ h1 h2 s1 s2
  omega

/-- A landing's RMW: the modification after the pre-cut's current one, and
current at the post-cut. -/
theorem landing_succ {k a i : Nat} {u v : Cell} (hc : r.Current) (hu : r.LiveAt k a u)
    (hv : r.LiveAt (k + 1) a v) (hs : r.birth (k + 1) a = r.birth k a)
    (hi : i < (r.witness.mo (r.life k a)).length) (hsite : r.site (r.life k a) i = .block k)
    (hone : r.OneWriteIn (r.life k a) k) :
    i = r.modAt (k + 1) a ∧ r.modAt k a + 1 = r.modAt (k + 1) a := by
  have h0 : r.modAt k a < i := by
    have := ((hc k a u hu).2 i hi).1
    rw [hsite] at this
    exact Nat.lt_of_not_le fun h => Nat.lt_irrefl k (this.mpr h)
  have h1 : i ≤ r.modAt (k + 1) a := by
    have := ((hc (k + 1) a v hv).2 i (by rw [life_succ hs]; exact hi)).1
    rw [life_succ hs, hsite] at this
    exact this.mp (Nat.lt_succ_self k)
  obtain ⟨hn, sn⟩ := between hc hu hv hs (n := r.modAt k a + 1) (by omega) (by omega)
  obtain ⟨hm, sm⟩ := between hc hu hv hs (n := r.modAt (k + 1) a) (by omega) (Nat.le_refl _)
  have e1 := hone _ _ hn hi sn hsite
  have e2 := hone _ _ hm hi sm hsite
  omega

theorem live_of_open {h : History} (hc : CountReplay h) {k : Nat} {x : Snapshot} {t : Ticket}
    (hx : h.cuts[k]? = some x) (ht : t ∈ x.opened) : ∃ v, x.live t.target = some v := by
  obtain ⟨-, v, hv, -⟩ := (hc.1 x (List.mem_of_getElem? hx)).2.2 t ht
  exact ⟨v, hv⟩

theorem live_of_lands {h : History} (hc : CountReplay h) {k : Nat} {b : Block} {t : Ticket}
    (hb : h.blocks[k]? = some b) (hm : b.motion = .lands t) :
    ∃ x u v, h.cuts[k]? = some x ∧ x.live t.target = some u ∧ b.post.live t.target = some v := by
  obtain ⟨x, hx⟩ := History.cut_of_block hb
  have hrep := hc.2.2 k x b hx hb
  rw [hm] at hrep
  obtain ⟨-, -, u, v, hu, hv⟩ := hrep.1
  exact ⟨x, u, v, hx, hu, hv⟩

end SelectedRun

open SelectedRun in
open Classical in
/-- **The all-ticket match of a valid selected run** (`CountReplay`): the
run's attributions, each field from the validity conditions (the module
docstring). -/
def SelectedRun.ticketMatch (C : Context) (r : SelectedRun) (hc : CountReplay r.history)
    (ok : EventsOK C r) : TicketWitnessMatch C r.history r.witness where
  birth := r.birth
  modAt := r.modAt
  cut k x a v hx hv := (ok.current k a v ⟨x, hx, hv⟩).1
  sameLife k x b a u v hx hb hu hv :=
    ok.sameLife k a u v ⟨x, hx, hu⟩ ⟨b.post, History.post_cut hb, hv⟩
  modMono k x b a u v hx hb hu hv :=
    have hu' : r.LiveAt k a u := ⟨x, hx, hu⟩
    have hv' : r.LiveAt (k + 1) a v := ⟨b.post, History.post_cut hb, hv⟩
    modMono ok.current hu' hv' (ok.sameLife k a u v hu' hv')
  frozenWrites k x b a u v hx hb hu hv hfu hfv :=
    have hu' : r.LiveAt k a u := ⟨x, hx, hu⟩
    have hv' : r.LiveAt (k + 1) a v := ⟨b.post, History.post_cut hb, hv⟩
    frozenWrites ok.current hu' hv' (ok.sameLife k a u v hu' hv')
      (ok.frozenBlock k a u v hu' hv' hfu hfv)
  freshLife k x b a v hx hb hu hv j y u hj hy hyu :=
    (ok.freshLife k a v ⟨b.post, History.post_cut hb, hv⟩ ⟨x, hx, hu⟩).1 j u hj ⟨y, hy, hyu⟩
  incarnation := r.incarnation
  index := r.index
  openRecord k x t hx ht := by
    obtain ⟨c, hc', htg, ham, hst, -, -, -, hland⟩ := ok.openTicket k t ⟨x, hx, ht⟩
    refine ⟨c, hc', htg, ham, hst, fun p i hl => ?_⟩
    obtain ⟨v, hv⟩ := live_of_open hc hx ht
    have hi := land_lt ok.coherent hc' hl
    rw [htg] at hi hland
    have := ((ok.current k t.target v ⟨x, hx, hv⟩).2 i hi).1
    exact Nat.lt_of_not_le fun h => (hland p i hl).2 (this.mpr h)
  callActor k x t c hx ht hcall hc' := by
    obtain ⟨c', hc'', -, -, -, hca, -⟩ := ok.openTicket k t ⟨x, hx, ht⟩
    have e : c = c' := Option.some.inj (hc'.symm.trans hc'')
    rw [e]; exact hca hcall
  keep k x y t hx hy ht ht' := ok.keep k t ⟨x, hx, ht⟩ ⟨y, hy, ht'⟩
  openActors k x t u c d hx ht hu htu _ hc' hd hact := by
    obtain ⟨c', hc'', -, -, -, -, -, hcp, hcl⟩ := ok.openTicket k t ⟨x, hx, ht⟩
    obtain ⟨d', hd'', -, -, -, -, -, hdp, hdl⟩ := ok.openTicket k u ⟨x, hx, hu⟩
    have ec : c = c' := Option.some.inj (hc'.symm.trans hc'')
    have ed : d = d' := Option.some.inj (hd.symm.trans hd'')
    subst ec ed
    have hij : r.index k t ≠ r.index k u := fun e => htu (ok.openInjective k t u ⟨x, hx, ht⟩ ⟨x, hx, hu⟩ e)
    have h2 := two_le_length_filter (f := fun e => decide
      (e.actor = c.actor ∧ e.check ≤ r.positionAt k c.actor ∧
        ∀ q n, e.land = some (q, n) → r.positionAt k c.actor ≤ q))
      hij hc' hd
      (decide_eq_true ⟨rfl, hcp, fun q n hl => (hcl q n hl).1⟩)
      (decide_eq_true ⟨hact.symm, by rw [hact]; exact hdp, fun q n hl => by
        rw [hact]; exact (hdl q n hl).1⟩)
    have := ok.oneOpen c.actor (r.positionAt k c.actor)
    omega
  opening j b t hb hm := by
    obtain ⟨c, hc', htg, hact, hobs⟩ := ok.opening j b t hb hm
    exact ⟨c, hc', htg, fun obs hl => ⟨hact.trans ((ok.ownActor j b hb).1.mp (by rw [hl]; rfl)), by
      obtain ⟨m, hm', hrc⟩ := hobs obs hl
      exact ⟨m, hm', hrc⟩⟩⟩
  landing l b t hb hm := by
    obtain ⟨c, p, i, hc', htg, hact, hland, hsite, hone⟩ := ok.landing l b t hb hm
    obtain ⟨x, u, v, hx, hu, hv⟩ := live_of_lands hc hb hm
    have hu' : r.LiveAt l t.target u := ⟨x, hx, hu⟩
    have hv' : r.LiveAt (l + 1) t.target v := ⟨b.post, History.post_cut hb, hv⟩
    have hi := land_lt ok.coherent hc' hland
    rw [htg] at hi hsite hone
    obtain ⟨e1, e2⟩ := landing_succ ok.current hu' hv' (ok.sameLife l t.target u v hu' hv') hi hsite hone
    exact ⟨c, p, hc', htg, by rw [hland, e1], e2, fun hl => hact.trans ((ok.ownActor l b hb).1.mp (by rw [hl]; rfl))⟩

/-- **The all-ticket match with the call's get** (`CountReplay`,
GETWIN-2): `ticketMatch`, and the record of the call's get's test and
landing the call's actor's, from `opening`'s and `landing`'s record of
the block's actor and `ownActor` (a call block's actor the call's
incarnation). -/
def SelectedRun.ticketMatchGet (C : Context) (r : SelectedRun) (hc : CountReplay r.history)
    (ok : EventsOK C r) : TicketWitnessMatchGet C r.history r.witness where
  toTicketWitnessMatch := r.ticketMatch C hc ok
  getOpening j b t c hb hl hm hd := by
    obtain ⟨c', hc', -, hact, -⟩ := ok.opening j b t hb hm
    have e : c = c' := Option.some.inj (hd.symm.trans hc')
    rw [e]; exact hact.trans ((ok.ownActor j b hb).1.mp (by rw [hl]; rfl))
  getLanding l b t c hb hl hm hd := by
    obtain ⟨c', -, -, hc', -, hact, -⟩ := ok.landing l b t hb hm
    have e : c = c' := Option.some.inj (hd.symm.trans hc')
    rw [e]; exact hact.trans ((ok.ownActor l b hb).1.mp (by rw [hl]; rfl))

/-- **The call's match with its get** (`Replay`, GETWIN-2): the
projection of `ticketMatchGet`, its base the projection's
(`callMatchGet_base`). -/
def SelectedRun.callMatchGet (C : Context) (r : SelectedRun) {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C r.history W s tr) (ok : EventsOK C r) :
    CallWitnessMatchGet C r.history r.witness :=
  (r.ticketMatchGet C hr.1 ok).toCallWitnessMatchGet hr

/-- **A selected run's projections** (not trusted): its replay, the
witness laws, and the two matches of its history to its witness. -/
structure Projection (C : Context) (r : SelectedRun) (W : List Nat) (s : RunState)
    (tr : List RunStep) where
  replay : Replay C r.history W s tr
  coherent : Coherent r.witness
  oneOpen : oneOpenCheck r.witness
  tickets : TicketWitnessMatch C r.history r.witness
  call : CallWitnessMatch C r.history r.witness

/-- **The projection** (`Replay`): the all-ticket match
(`SelectedRun.ticketMatch`), and the call's from it
(`TicketWitnessMatch.toCallWitnessMatch`). -/
def SelectedRun.project (C : Context) (r : SelectedRun) {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C r.history W s tr) (ok : EventsOK C r) :
    Projection C r W s tr :=
  ⟨hr, ok.coherent, ok.oneOpen, r.ticketMatch C hr.1 ok, (r.ticketMatch C hr.1 ok).toCallWitnessMatch hr⟩

/-! ## The attributions kept -/

section
variable {C : Context} {r : SelectedRun} {hc : CountReplay r.history} {ok : EventsOK C r}

theorem SelectedRun.ticketMatch_incarnation : (r.ticketMatch C hc ok).incarnation = r.incarnation := rfl
theorem SelectedRun.ticketMatch_index : (r.ticketMatch C hc ok).index = r.index := rfl
theorem SelectedRun.ticketMatch_birth : (r.ticketMatch C hc ok).birth = r.birth := rfl
theorem SelectedRun.ticketMatch_modAt : (r.ticketMatch C hc ok).modAt = r.modAt := rfl

theorem SelectedRun.project_tickets {W : List Nat} {s : RunState} {tr : List RunStep}
    (hr : Replay C r.history W s tr) : (r.project C hr ok).tickets = r.ticketMatch C hr.1 ok := rfl

theorem SelectedRun.project_call_record {W : List Nat} {s : RunState} {tr : List RunStep}
    (hr : Replay C r.history W s tr) :
    (r.project C hr ok).call.record = (r.ticketMatch C hr.1 ok).recordOf := rfl

theorem SelectedRun.ticketMatchGet_base :
    (r.ticketMatchGet C hc ok).toTicketWitnessMatch = r.ticketMatch C hc ok := rfl

theorem SelectedRun.callMatchGet_base {W : List Nat} {s : RunState} {tr : List RunStep}
    (hr : Replay C r.history W s tr) :
    (r.callMatchGet C hr ok).toCallWitnessMatch = (r.project C hr ok).call := rfl

end

end EpisodeReplay
end LeanObjectModel
