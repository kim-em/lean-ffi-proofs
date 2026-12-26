/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ReplayReads

/-!
# The episode budget from a sized workload (SIZED-HEADROOM)

`EpisodeReplay.EpisodeBudget` is a premise on the workload: at every cut,
each live count's episode spend and the weights of its open tickets total
at most `headroomIncs` maximal increments. This file derives it from a
count of actors, `Sized`, through an explicit correspondence between one
count replay and one witness covering every charged ticket,
`TicketWitnessMatch C h w`.

**Both the correspondence and the count are premises, not facts.**
`TicketWitnessMatch` is proved for its replay and witness where it is
used (as the tests do for theirs), or projected from a selected
execution satisfying `EventsOK` whose history is a `CountReplay`
(`SelectedRun.ticketMatch`, SelectedExecution.lean; `EventsOK` alone
does not give the `CountReplay`); that the runs of a real execution are realized
by such selected executions is open with `CallWitnessMatch`'s
(RUNTIME-COVERAGE, STATUS.md). `Sized` is a
condition on the workload (`WorkloadCredits`), a premise of
`episodeBudget_of_sized`, not a property of the runtime.

What a match supplies, for every ticket the budget charges (each positive
checked add in flight: a stale check, an acquisition, a get's checked
increment, the call's own add among them):
- each cut's counts as witness modifications (`CutWitnessMatch`, the cut
  fields of `CallWitnessMatch`: lifetimes, current modifications, at most
  one write between frozen counts; and a fresh lifetime for an address
  allocated again);
- each open ticket's witness record (`index`, kept while the ticket stays
  open): its lifetime and amount, its thread for a stale check (the
  call's incarnation for the call's ticket, `callActor`), its landing, if
  recorded, after the cut's modification (`openRecord`);
- distinct actors for distinct tickets open on one count at one cut
  (`openActors`);
- each opening's record and lifetime, with the call's actor and observed
  count for a call check (`opening`); each landing's record, its RMW the
  modification after the pre-cut's and current at the post-cut, with the
  call's actor for a call landing (`landing`).

The workload's count (`Sized`), at each live count of each cut: the
supplied entry spend carried by the frozen stretch, when the stretch
reaches the entry (`WorkloadCredits.entryCap`, bounding the supplied
spend, `EntryFits`), plus one maximal increment for each distinct actor
whose landing the stretch has replayed (`landedActors`) and for each
distinct actor with a ticket open on the count (`openActorsAt`), at most
`headroomIncs` maximal increments. The two counts add: an actor may be in
both.

Proved:
- `episodeBudget_of_sized`: with `Coherent` and `oneOpenCheck`, a sized
  workload meets the episode budget at the supplied entry spend. The
  spend is the entry's carried plus the stretch's landings, each at most
  one maximal increment (`spend_bound`); the stretch's landings are of
  distinct actors (`landed_actors_ne`:
  `ActorWitness.atMostOneLandingPerEpisode` over the stretch's witness
  episode, `CutWitnessMatch.episode_between`); an open ticket's weight is
  at most one maximal increment (`literalWeight_le`);
- `TicketWitnessMatch.toCallWitnessMatch`: with `Replay`, the match
  projects to the call's (`CallWitnessMatch`): an environment block keeps
  the call's ticket open (`Replay.callTicket_kept`), so the call's next own
  step lands the ticket its check opened, with the check's record;
- `TicketWitnessMatchGet.toCallWitnessMatchGet`: with the call's get's
  records the call's actor's (`TicketWitnessMatchGet`, GETWIN-2), the
  projection carries them (`CallWitnessMatchGet`); its base is
  `toCallWitnessMatch`'s;
- `TicketWitnessMatch.sized_of_small`: a short history with few tickets
  open is sized.

Nothing here is trusted (docs/TRUST.md's coverage block lists the
definitions).
-/

@[expose] public section

namespace LeanObjectModel
namespace EpisodeReplay

open ActorWitness

/-! ## The correspondence -/

/-- **A replay's cuts matched to a witness** (not trusted: a premise, the
module docstring): `CallWitnessMatch`'s cut fields. Each address's
allocation at each cut (its lifetime `⟨a, birth k a⟩`), kept across a
block where it is live both sides; the modification current at each cut,
of the cut's count, not moving back across a block, and at most one past
the pre-cut's between two frozen counts (`frozenWrites`, the
`CallWitnessMatch` docstring); and an address live again after a gap a
fresh allocation, distinct from every earlier cut's (`freshLife`:
`Lifetime` tells reused storage apart). -/
structure CutWitnessMatch (h : History) (w : C11Witness) where
  /-- The allocation of an address at a cut. -/
  birth : Nat → Nat → Nat
  /-- The modification of an address's lifetime current at a cut. -/
  modAt : Nat → Nat → Nat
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
  freshLife : ∀ (k : Nat) (x : Snapshot) (b : Block) (a : Nat) (v : Cell),
    h.cuts[k]? = some x → h.blocks[k]? = some b → x.live a = none → b.post.live a = some v →
    ∀ (j : Nat) (y : Snapshot) (u : Cell), j ≤ k → h.cuts[j]? = some y → y.live a = some u →
      birth (k + 1) a ≠ birth j a

/-- An address's lifetime at a cut. -/
def CutWitnessMatch.life {h : History} {w : C11Witness} (m : CutWitnessMatch h w) (k a : Nat) :
    Lifetime :=
  ⟨a, m.birth k a⟩

/-- A stale check's record of its thread (not trusted): the witness
record's actor has the ticket's thread ID. An acquisition's or a get's
record carries no thread; its actor is the match's attribution. -/
def staleTidAgrees (t : Ticket) (c : CheckedAdd) : Prop :=
  match t.record with
  | .staleCheck tid _ => c.actor.tid = tid
  | _ => True

/-- **A replay and a witness matched on every ticket** (not trusted: a
premise, proved where it is used, the module docstring): the cuts matched
(`CutWitnessMatch`); the call's incarnation; each ticket open at a cut
mapped to a witness record (`index`, per cut: ticket identities may be
reused), its lifetime and amount, its thread for a stale check, and its
recorded landing, if any, after the cut's modification (`openRecord`),
the call's ticket's record the call's incarnation's, open at entry or at
the end included (`callActor`), the record kept while the ticket stays open (`keep`); distinct tickets
open on one count at one cut of distinct actors (`openActors`); each
opening's record at its post-cut, of the pre-cut's lifetime, the call's
actor and observed count for a call check (`opening`); each landing's
record at its pre-cut, its RMW the modification after the pre-cut's and
current at the post-cut, the call's actor for a call landing
(`landing`). -/
structure TicketWitnessMatch (C : Context) (h : History) (w : C11Witness)
    extends CutWitnessMatch h w where
  /-- The call's incarnation. -/
  incarnation : Nat
  /-- The witness record of a ticket open at a cut. -/
  index : Nat → Ticket → Nat
  openRecord : ∀ (k : Nat) (x : Snapshot) (t : Ticket), h.cuts[k]? = some x → t ∈ x.opened →
    ∃ c, w.checks[index k t]? = some c ∧ c.target = ⟨t.target, birth k t.target⟩ ∧
      c.amount = t.amount ∧ staleTidAgrees t c ∧
      ∀ p j, c.land = some (p, j) → modAt k t.target < j
  callActor : ∀ (k : Nat) (x : Snapshot) (t : Ticket) (c : CheckedAdd), h.cuts[k]? = some x →
    t ∈ x.opened → t.ofCall C.tid → w.checks[index k t]? = some c → c.actor = ⟨C.tid, incarnation⟩
  keep : ∀ (k : Nat) (x y : Snapshot) (t : Ticket), h.cuts[k]? = some x → h.cuts[k + 1]? = some y →
    t ∈ x.opened → t ∈ y.opened → index (k + 1) t = index k t
  openActors : ∀ (k : Nat) (x : Snapshot) (t u : Ticket) (c d : CheckedAdd), h.cuts[k]? = some x →
    t ∈ x.opened → u ∈ x.opened → t ≠ u → t.target = u.target →
    w.checks[index k t]? = some c → w.checks[index k u]? = some d → c.actor ≠ d.actor
  opening : ∀ (j : Nat) (b : Block) (t : Ticket), h.blocks[j]? = some b → b.motion = .opens t →
    ∃ c, w.checks[index (j + 1) t]? = some c ∧ c.target = ⟨t.target, birth j t.target⟩ ∧
      ∀ r, b.call = some (.check r) → c.actor = ⟨C.tid, incarnation⟩ ∧
        ∃ src, (w.mo c.target)[c.source]? = some src ∧ src.rc = r
  landing : ∀ (l : Nat) (b : Block) (t : Ticket), h.blocks[l]? = some b → b.motion = .lands t →
    ∃ c p, w.checks[index l t]? = some c ∧ c.target = ⟨t.target, birth l t.target⟩ ∧
      c.land = some (p, modAt (l + 1) t.target) ∧ modAt l t.target + 1 = modAt (l + 1) t.target ∧
      (b.call = some .land → c.actor = ⟨C.tid, incarnation⟩)

/-- **A ticket match with the call's get** (not trusted: a premise, like
`TicketWitnessMatch`, GETWIN-2): the record of the call's get's test (a
block with `.getCheck`, at the opening's post-cut) and of its landing
(`.getLand`, at the landing's pre-cut) the call's actor's. The consumers
take `TicketWitnessMatch`; `SelectedRun.ticketMatchGet` gives this, and
`toCallWitnessMatchGet` projects it to the call's (`CallWitnessMatchGet`). -/
structure TicketWitnessMatchGet (C : Context) (h : History) (w : C11Witness)
    extends TicketWitnessMatch C h w where
  getOpening : ∀ (j : Nat) (b : Block) (t : Ticket) (c : CheckedAdd), h.blocks[j]? = some b →
    b.call = some .getCheck → b.motion = .opens t → w.checks[index (j + 1) t]? = some c →
    c.actor = ⟨C.tid, incarnation⟩
  getLanding : ∀ (l : Nat) (b : Block) (t : Ticket) (c : CheckedAdd), h.blocks[l]? = some b →
    b.call = some .getLand → b.motion = .lands t → w.checks[index l t]? = some c →
    c.actor = ⟨C.tid, incarnation⟩

/-! ## The workload's count -/

/-- An address frozen at a cut (not trusted). -/
def frozenAtCut (h : History) (a k : Nat) : Prop :=
  ∃ x v, h.cuts[k]? = some x ∧ x.live a = some v ∧ Frozen v.rc

open Classical in
/-- **The start of the frozen stretch** ending at a cut (not trusted): at
a frozen cut, the first cut of the run of frozen cuts of the address
ending there (the cut itself when the one before is not frozen). At an
unfrozen cut it is not a stretch's start (after a frozen run it is that
run's); its uses (`landedBlocks`, `Sized`) test that the cut is frozen. -/
noncomputable def stretchStart (h : History) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if frozenAtCut h a k then stretchStart h a k else k + 1

/-- A block landing a ticket on an address (not trusted). -/
def landsOn (h : History) (a j : Nat) : Prop :=
  ∃ b t, h.blocks[j]? = some b ∧ b.motion = .lands t ∧ t.target = a

open Classical in
/-- **The landings the frozen stretch has replayed** (not trusted): at a
frozen cut, the blocks before it landing on the address whose post-cuts
are in its stretch; none at an unfrozen cut. -/
noncomputable def landedBlocks (h : History) (a k : Nat) : List Nat :=
  if frozenAtCut h a k then
    (List.range k).filter fun j => decide (stretchStart h a k ≤ j + 1 ∧ landsOn h a j)
  else []

/-- The ticket a block lands, if it lands one. -/
def History.landTicket (h : History) (j : Nat) : Option Ticket :=
  match h.blocks[j]? with
  | some b =>
      match b.motion with
      | .lands t => some t
      | _ => none
  | none => none

open Classical in
/-- **The actors of the stretch's landings** (not trusted): each replayed
landing's record's actor.
Copied over a selected run's fields as `SelectedRun.landedActors`
(SelectedPrefix.lean), kept equal by `SelectedRun.ticketMatch_landedActors`. -/
noncomputable def TicketWitnessMatch.landedActors {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) (k a : Nat) : List ActorId :=
  (landedBlocks h a k).filterMap fun j =>
    (h.landTicket j).bind fun t => (w.checks[m.index j t]?).map CheckedAdd.actor

/-- **The actors with a ticket open on a count at a cut** (not trusted).
Copied over a selected run's fields as `SelectedRun.openActorsAt`
(SelectedPrefix.lean), kept equal by `SelectedRun.ticketMatch_openActorsAt`. -/
def TicketWitnessMatch.openActorsAt {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) (k : Nat) (x : Snapshot) (a : Nat) : List ActorId :=
  (x.opened.filter fun t => t.target == a).filterMap fun t =>
    (w.checks[m.index k t]?).map CheckedAdd.actor

/-- The number of distinct actors in a list (not trusted). -/
def distinctCount (l : List ActorId) : Nat :=
  l.eraseDups.length

/-- **A workload's credits** (not trusted): a cap on the supplied entry
spend of each lifetime. -/
structure WorkloadCredits where
  entryCap : Lifetime → Nat

/-- **The entry spend within its cap** (not trusted): each frozen count's
supplied entry spend at most its lifetime's cap. The spend is the
caller's (`CountReplay`, at least its deficit); the real entry spend's
discharge is OP3-6b's (STATUS.md).
Copied over a selected run's fields as `SelectedRun.EntryFits`
(SelectedPrefix.lean), kept equal by `SelectedRun.ticketMatch_entryFits`. -/
def TicketWitnessMatch.EntryFits {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) (p : WorkloadCredits) : Prop :=
  ∀ a v, h.entry.live a = some v → Frozen v.rc → v.spent ≤ p.entryCap (m.life 0 a)

open Classical in
/-- **The workload's charge on a count at a cut** (not trusted): the entry
cap when the frozen stretch reaches the entry, plus one maximal increment
for each distinct actor whose landing the stretch has replayed and for
each distinct actor with a ticket open on the count.
Copied over a selected run's fields as `SelectedRun.charge`
(SelectedPrefix.lean), kept equal by `SelectedRun.ticketMatch_charge`. -/
noncomputable def TicketWitnessMatch.charge {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) (p : WorkloadCredits) (k : Nat) (x : Snapshot) (a : Nat) : Nat :=
  (if frozenAtCut h a k ∧ stretchStart h a k = 0 then p.entryCap (m.life 0 a) else 0) +
    Layout.rcIncMax * (distinctCount (m.landedActors k a) + distinctCount (m.openActorsAt k x a))

/-- **A sized workload** (not trusted: a premise on the workload, the
module docstring): at every live count of every cut, the charge
(`charge`) at most `headroomIncs` maximal increments. Every charged ticket
is counted: a stale check, an acquisition, a get's checked increment, the
call's own add.
Copied over a selected run's fields as `SelectedRun.Sized`
(SelectedPrefix.lean), kept equal by `SelectedRun.ticketMatch_sized`. -/
def TicketWitnessMatch.Sized {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) (p : WorkloadCredits) : Prop :=
  ∀ (k : Nat) (x : Snapshot) (a : Nat) (v : Cell), h.cuts[k]? = some x → x.live a = some v →
    m.charge p k x a ≤ headroomIncs * Layout.rcIncMax

/-! ## Lists -/

theorem eraseDups_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: l, hn => by
    rw [List.nodup_cons] at hn
    rw [List.eraseDups_cons]
    have hf : (l.filter fun b => !b == a) = l :=
      List.filter_eq_self.mpr fun b hb => by
        have : b ≠ a := fun e => hn.1 (e ▸ hb)
        simpa using this
    rw [hf, eraseDups_of_nodup hn.2]

theorem length_eraseDups_le {α : Type} [BEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => Nat.le_refl _
  | 0, _ :: _, hl => absurd hl (by simp)
  | n + 1, a :: l, hl => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h1 := List.length_filter_le (fun b => !b == a) l
    have h2 := length_eraseDups_le n (l.filter fun b => !b == a)
      (by simp only [List.length_cons] at hl; omega)
    omega

theorem distinctCount_le (l : List ActorId) : distinctCount l ≤ l.length :=
  length_eraseDups_le _ l (Nat.le_refl _)

theorem distinctCount_of_nodup {l : List ActorId} (hn : l.Nodup) : distinctCount l = l.length := by
  unfold distinctCount; rw [eraseDups_of_nodup hn]

theorem nodup_filterMap_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, l.Nodup →
      (∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ x y, f i = some x → f j = some y → x ≠ y) →
      (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | i :: l, hn, hf => by
    rw [List.nodup_cons] at hn
    have ih := nodup_filterMap_of hn.2 fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)
    rw [List.filterMap_cons]
    cases hi : f i with
    | none => exact ih
    | some x =>
      refine List.nodup_cons.mpr ⟨fun hx => ?_, ih⟩
      obtain ⟨j, hj, hjx⟩ := List.mem_filterMap.mp hx
      exact hf i (List.mem_cons_self) j (List.mem_cons_of_mem _ hj)
        (fun e => hn.1 (e ▸ hj)) x x hi hjx rfl

theorem length_filterMap_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ i ∈ l, ∃ x, f i = some x) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | i :: l, hf => by
    obtain ⟨x, hx⟩ := hf i List.mem_cons_self
    rw [List.filterMap_cons, hx, List.length_cons, List.length_cons,
      length_filterMap_of fun j hj => hf j (List.mem_cons_of_mem _ hj)]

/-- A well-formed ticket's literal weight is at most one maximal increment. -/
theorem literalWeight_le {t : Ticket} (ht : t.WF) : literalWeight t ≤ Layout.rcIncMax := by
  obtain ⟨-, h1, h2⟩ := ht
  unfold literalWeight
  split
  · exact Nat.le_refl _
  · next heq =>
    rw [heq] at h2
    rw [h2.2.1]; exact h1
  · decide
  · exact Nat.zero_le _

theorem sum_literalWeight_le :
    ∀ (l : List Ticket), (∀ t ∈ l, t.WF) →
      (l.map literalWeight).sum ≤ Layout.rcIncMax * l.length
  | [], _ => Nat.zero_le _
  | t :: l, hl => by
    have h1 := literalWeight_le (hl t List.mem_cons_self)
    have h2 := sum_literalWeight_le l fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-! ## The frozen stretch -/

theorem frozenAtCut_iff {h : History} {a k : Nat} {x : Snapshot} {v : Cell}
    (hx : h.cuts[k]? = some x) (hv : x.live a = some v) : frozenAtCut h a k ↔ Frozen v.rc := by
  refine ⟨fun ⟨x', v', hx', hv', hf⟩ => ?_, fun hf => ⟨x, v, hx, hv, hf⟩⟩
  rw [hx] at hx'; cases hx'
  rw [hv] at hv'; cases hv'
  exact hf

theorem stretchStart_le (h : History) (a : Nat) : ∀ k, stretchStart h a k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    simp only [stretchStart]
    split
    · exact Nat.le_succ_of_le (stretchStart_le h a k)
    · exact Nat.le_refl _

theorem stretchStart_succ_pos {h : History} {a k : Nat} (hf : frozenAtCut h a k) :
    stretchStart h a (k + 1) = stretchStart h a k := by
  simp only [stretchStart, ite_eq_left hf]

theorem stretchStart_succ_neg {h : History} {a k : Nat} (hf : ¬ frozenAtCut h a k) :
    stretchStart h a (k + 1) = k + 1 := by
  simp only [stretchStart, ite_eq_right hf]

/-- A frozen cut's stretch is frozen throughout. -/
theorem stretch_frozen (h : History) (a : Nat) :
    ∀ k, frozenAtCut h a k → FrozenCuts h a (stretchStart h a k) k
  | 0, hf => fun j h1 h2 => by
    obtain rfl : j = 0 := by simp only [stretchStart] at h1; omega
    exact hf
  | k + 1, hf => by
    by_cases hk : frozenAtCut h a k
    · rw [stretchStart_succ_pos hk]
      intro j h1 h2
      by_cases hj : j ≤ k
      · exact stretch_frozen h a k hk j h1 hj
      · obtain rfl : j = k + 1 := by omega
        exact hf
    · rw [stretchStart_succ_neg hk]
      intro j h1 h2
      obtain rfl : j = k + 1 := by omega
      exact hf

/-! ## No thaw between frozen cuts, for the cut fields -/

theorem CutWitnessMatch.frozen_between_aux {h : History} {w : C11Witness}
    (link : CutWitnessMatch h w) {a lo : Nat} :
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
        simp only [CutWitnessMatch.life, hs, hb]
      rw [e]; exact hmm

/-- **No thaw between frozen cuts** (`CallWitnessMatch.frozen_between`,
for the cut fields). -/
theorem CutWitnessMatch.frozen_between {h : History} {w : C11Witness}
    (link : CutWitnessMatch h w) {a lo hi : Nat} (hle : lo ≤ hi) (hf : FrozenCuts h a lo hi) :
    link.life hi a = link.life lo a ∧ link.modAt lo a ≤ link.modAt hi a ∧
      ∀ i, link.modAt lo a ≤ i → i ≤ link.modAt hi a → frozenAt w (link.life lo a) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hb, hm, hfr⟩ := link.frozen_between_aux d hf
  exact ⟨by simp only [CutWitnessMatch.life, hb], hm, hfr⟩

/-- **The frozen stretch within one witness episode**
(`CallWitnessMatch.episode_between`, for the cut fields). -/
theorem CutWitnessMatch.episode_between {h : History} {w : C11Witness}
    (link : CutWitnessMatch h w) {a lo hi : Nat} (hle : lo ≤ hi) (hf : FrozenCuts h a lo hi) :
    ∃ e, e ≤ link.modAt lo a ∧ InEpisode w (link.life lo a) e (link.modAt lo a) ∧
      InEpisode w (link.life lo a) e (link.modAt hi a) := by
  obtain ⟨-, hm, hfr⟩ := link.frozen_between hle hf
  obtain ⟨e, he, hs, hall⟩ := exists_episode _ (hfr _ (Nat.le_refl _) hm)
  refine ⟨e, he, ⟨he, hs, hall⟩, ⟨Nat.le_trans he hm, hs, fun j h1 h2 => ?_⟩⟩
  by_cases hj : j ≤ link.modAt lo a
  · exact hall j h1 hj
  · exact hfr j (by omega) h2

/-! ## The spend -/

/-- A block's amount on an address: at most one maximal increment, and
none unless it lands there. -/
theorem amountAt_le {h : History} (r : CountReplay h) {k : Nat} {x : Snapshot} {b : Block}
    (hx : h.cuts[k]? = some x) (hb : h.blocks[k]? = some b) (a : Nat) :
    b.motion.amountAt a ≤ Layout.rcIncMax ∧ (b.motion.amountAt a ≠ 0 → landsOn h a k) := by
  have hrep := r.2.2 k x b hx hb
  cases hm : b.motion with
  | ordinary => exact ⟨Nat.zero_le _, fun h0 => absurd rfl h0⟩
  | opens t => exact ⟨Nat.zero_le _, fun h0 => absurd rfl h0⟩
  | lands t =>
    rw [hm] at hrep
    have hwf := ((r.1 x (List.mem_of_getElem? hx)).2.2 t hrep.1.1).1
    simp only [Move.amountAt]
    split
    · next ht => exact ⟨hwf.2.1, fun _ => ⟨b, t, hb, hm, ht⟩⟩
    · exact ⟨Nat.zero_le _, fun h0 => absurd rfl h0⟩

open Classical in
theorem landedBlocks_succ_length {h : History} {a k : Nat} (hk : frozenAtCut h a (k + 1)) :
    (landedBlocks h a (k + 1)).length =
      (if frozenAtCut h a k then (landedBlocks h a k).length else 0) +
        (if landsOn h a k then 1 else 0) := by
  unfold landedBlocks
  rw [ite_eq_left hk, List.range_succ, List.filter_append, List.length_append]
  by_cases hf : frozenAtCut h a k
  · rw [ite_eq_left hf, ite_eq_left hf, stretchStart_succ_pos hf]
    have hle := stretchStart_le h a k
    by_cases hl : landsOn h a k
    · simp [hl, show stretchStart h a k ≤ k + 1 by omega]
    · simp [hl]
  · rw [ite_eq_right hf, stretchStart_succ_neg hf]
    have h0 : ((List.range k).filter fun j => decide (k + 1 ≤ j + 1 ∧ landsOn h a j)) = [] :=
      List.filter_eq_nil_iff.mpr fun j hj => by
        rw [List.mem_range] at hj
        simp only [decide_eq_true_eq, not_and]
        intro h1; omega
    rw [h0]
    by_cases hl : landsOn h a k
    · simp [hl]
    · simp [hl]

open Classical in
/-- **The spend of a count**: zero at an unfrozen cut; at a frozen cut at
most the entry's carried, when the stretch reaches the entry, plus one
maximal increment for each of the stretch's landings. -/
theorem spend_bound {h : History} (r : CountReplay h) {a E : Nat}
    (he : ∀ v, h.entry.live a = some v → Frozen v.rc → v.spent ≤ E) :
    ∀ (k : Nat) (x : Snapshot) (v : Cell), h.cuts[k]? = some x → x.live a = some v →
      (¬ Frozen v.rc → v.spent = 0) ∧
      (Frozen v.rc → v.spent ≤ (if stretchStart h a k = 0 then E else 0) +
        Layout.rcIncMax * (landedBlocks h a k).length)
  | 0, x, v, hx, hv => by
    rw [History.cuts_getElem_zero] at hx
    cases hx
    obtain ⟨-, h0⟩ := r.2.1 a v hv
    refine ⟨h0, fun hf => ?_⟩
    have := he v hv hf
    simp only [stretchStart, ite_true]
    omega
  | k + 1, y, v, hy, hv => by
    obtain ⟨b, hb, rfl⟩ := History.block_of_cut hy
    obtain ⟨x, hx⟩ := History.cut_of_block hb
    have hrep := (r.2.2 k x b hx hb).2 a v hv
    obtain ⟨hn, hnl⟩ := amountAt_le r hx hb a
    cases hu : x.live a with
    | none =>
      rw [hu] at hrep
      exact ⟨fun _ => hrep.1, fun _ => by rw [hrep.1]; exact Nat.zero_le _⟩
    | some u =>
      rw [hu] at hrep
      have hsp := hrep.2
      refine ⟨fun hf => by rw [hsp, ite_eq_right hf], fun hf => ?_⟩
      have hk1 : frozenAtCut h a (k + 1) := ⟨b.post, v, hy, hv, hf⟩
      rw [hsp, ite_eq_left hf, landedBlocks_succ_length hk1]
      have hind : b.motion.amountAt a ≤ Layout.rcIncMax * (if landsOn h a k then 1 else 0) := by
        by_cases hl : landsOn h a k
        · rw [ite_eq_left hl, Nat.mul_one]; exact hn
        · rw [ite_eq_right hl, Nat.mul_zero]
          exact Nat.le_of_eq (Classical.byContradiction fun h0 => hl (hnl h0))
      by_cases hfu : Frozen u.rc
      · have hfk : frozenAtCut h a k := (frozenAtCut_iff hx hu).mpr hfu
        rw [ite_eq_left hfu, ite_eq_left hfk, stretchStart_succ_pos hfk, Nat.mul_add]
        have := (spend_bound r he k x u hx hu).2 hfu
        omega
      · have hfk : ¬ frozenAtCut h a k := fun h' => hfu ((frozenAtCut_iff hx hu).mp h')
        rw [ite_eq_right hfu, ite_eq_right hfk, stretchStart_succ_neg hfk, ite_eq_right (by omega), Nat.zero_add,
          Nat.zero_add, Nat.zero_add]
        exact hind

/-! ## Distinct actors -/

/-- **The stretch's landings are of distinct actors**: two landings on one
address, with post-cuts in one frozen stretch, have records of distinct
actors (`ActorWitness.atMostOneLandingPerEpisode`: both charge the
stretch's witness episode, while their RMWs are distinct modifications). -/
theorem landed_actors_ne {C : Context} {h : History} {w : C11Witness} (r : CountReplay h)
    (m : TicketWitnessMatch C h w) (hc : Coherent w) (ho : oneOpenCheck w)
    {a lo hi j₁ j₂ : Nat} (hf : FrozenCuts h a lo hi) (hlo : lo ≤ j₁ + 1) (hlt : j₁ < j₂)
    (hhi : j₂ + 1 ≤ hi) {b₁ b₂ : Block} {t₁ t₂ : Ticket}
    (h₁ : h.blocks[j₁]? = some b₁) (h₂ : h.blocks[j₂]? = some b₂)
    (m₁ : b₁.motion = .lands t₁) (m₂ : b₂.motion = .lands t₂)
    (a₁ : t₁.target = a) (a₂ : t₂.target = a) {c₁ c₂ : CheckedAdd}
    (hc₁ : w.checks[m.index j₁ t₁]? = some c₁) (hc₂ : w.checks[m.index j₂ t₂]? = some c₂) :
    c₁.actor ≠ c₂.actor := by
  intro hact
  subst a₁
  obtain ⟨x₁, p₁, hx₁, htg₁, hland₁, -, -⟩ := m.landing j₁ b₁ t₁ h₁ m₁
  obtain ⟨x₂, p₂, hx₂, htg₂, hland₂, hsucc₂, -⟩ := m.landing j₂ b₂ t₂ h₂ m₂
  rw [hc₁] at hx₁; cases hx₁
  rw [hc₂] at hx₂; cases hx₂
  rw [a₂] at htg₂ hland₂ hsucc₂
  -- the lifetime is kept across both landings
  have keepLife : ∀ {j : Nat} {b : Block} {t : Ticket}, h.blocks[j]? = some b → b.motion = .lands t →
      m.birth (j + 1) t.target = m.birth j t.target := by
    intro j b t hb hm
    obtain ⟨x, hx⟩ := History.cut_of_block hb
    have hrep := r.2.2 j x b hx hb
    rw [hm] at hrep
    obtain ⟨-, -, u, v, hu, hv⟩ := hrep.1
    exact m.sameLife j x b t.target u v hx hb hu hv
  have hs₁ := keepLife h₁ m₁
  have hs₂ := keepLife h₂ m₂
  rw [a₂] at hs₂
  have hfs : FrozenCuts h t₁.target (j₁ + 1) (j₂ + 1) := fun k h1 h2 => hf k (by omega) (by omega)
  obtain ⟨hlife, -, -⟩ := m.toCutWitnessMatch.frozen_between (show j₁ + 1 ≤ j₂ + 1 by omega) hfs
  obtain ⟨-, hmo, -⟩ := m.toCutWitnessMatch.frozen_between (show j₁ + 1 ≤ j₂ by omega)
    (hfs.mono (Nat.le_succ _))
  obtain ⟨e, -, he₁, he₂⟩ := m.toCutWitnessMatch.episode_between (show j₁ + 1 ≤ j₂ + 1 by omega) hfs
  have hb : m.birth (j₂ + 1) t₁.target = m.birth (j₁ + 1) t₁.target := by
    have := congrArg Lifetime.birth hlife
    simpa only [CutWitnessMatch.life] using this
  have ho₁ : m.toCutWitnessMatch.life (j₁ + 1) t₁.target = c₁.target := by
    rw [htg₁]; simp only [CutWitnessMatch.life, hs₁]
  have ht : c₁.target = c₂.target := by
    rw [htg₁, htg₂, ← hs₂, hb, hs₁]
  have hk : Charges w c₁.target e (m.modAt (j₁ + 1) t₁.target) := by
    rw [← ho₁]; exact .inl he₁
  have hl : Charges w c₂.target e (m.modAt (j₂ + 1) t₁.target) := by
    rw [← ht, ← ho₁]; exact .inl he₂
  have hij := atMostOneLandingPerEpisode hc ho hc₁ hc₂ hact ht hland₁ hland₂ hk hl
  rw [hij, hc₂] at hc₁
  cases hc₁
  rw [hland₁] at hland₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hland₂
  have := hland₂.2
  omega

open Classical in
/-- The stretch's replayed landings, each with its ticket's record. -/
theorem landedBlocks_mem {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) {a k j : Nat} (hj : j ∈ landedBlocks h a k) :
    frozenAtCut h a k ∧ j < k ∧ stretchStart h a k ≤ j + 1 ∧
      ∃ b t c, h.blocks[j]? = some b ∧ b.motion = .lands t ∧ t.target = a ∧
        h.landTicket j = some t ∧ w.checks[m.index j t]? = some c := by
  unfold landedBlocks at hj
  split at hj
  · next hf =>
    obtain ⟨hr, hp⟩ := List.mem_filter.mp hj
    obtain ⟨hs, b, t, hb, hm, ht⟩ := of_decide_eq_true hp
    obtain ⟨c, -, hc, -⟩ := m.landing j b t hb hm
    refine ⟨hf, List.mem_range.mp hr, hs, b, t, c, hb, hm, ht, ?_, hc⟩
    simp only [History.landTicket, hb, hm]
  · cases hj

/-- At most as many replayed landings as distinct actors of them. -/
theorem landedBlocks_le {C : Context} {h : History} {w : C11Witness} (r : CountReplay h)
    (m : TicketWitnessMatch C h w) (hc : Coherent w) (ho : oneOpenCheck w) (a k : Nat) :
    (landedBlocks h a k).length ≤ distinctCount (m.landedActors k a) := by
  have hall : ∀ j ∈ landedBlocks h a k, ∃ α, ((h.landTicket j).bind fun t =>
      (w.checks[m.index j t]?).map CheckedAdd.actor) = some α := by
    intro j hj
    obtain ⟨-, -, -, b, t, c, -, -, -, hlt, hc⟩ := landedBlocks_mem m hj
    exact ⟨c.actor, by rw [hlt]; simp [hc]⟩
  have hnd : (landedBlocks h a k).Nodup := by
    unfold landedBlocks
    split
    · exact List.Nodup.sublist List.filter_sublist List.nodup_range
    · exact List.nodup_nil
  have hlen := length_filterMap_of hall
  have hnd' : (m.landedActors k a).Nodup := by
    refine nodup_filterMap_of hnd fun i hi j hj hij α β hα hβ => ?_
    obtain ⟨hf, hik, hsi, bi, ti, ci, hbi, hmi, hti, hli, hci⟩ := landedBlocks_mem m hi
    obtain ⟨-, hjk, hsj, bj, tj, cj, hbj, hmj, htj, hlj, hcj⟩ := landedBlocks_mem m hj
    rw [hli] at hα; rw [hlj] at hβ
    simp only [Option.bind_some, hci, hcj, Option.map_some, Option.some.injEq] at hα hβ
    subst hα hβ
    have hfr := stretch_frozen h a k hf
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact landed_actors_ne r m hc ho hfr hsi hlt (by omega) hbi hbj hmi hmj hti htj hci hcj
    · exact (landed_actors_ne r m hc ho hfr hsj hlt (by omega) hbj hbi hmj hmi htj hti hcj hci).symm
  unfold TicketWitnessMatch.landedActors at hnd' ⊢
  rw [distinctCount_of_nodup hnd', hlen]
  exact Nat.le_refl _

/-- At most as many tickets open on a count as distinct actors of them. -/
theorem openTickets_le {C : Context} {h : History} {w : C11Witness} (r : CountReplay h)
    (m : TicketWitnessMatch C h w) {k : Nat} {x : Snapshot} (hx : h.cuts[k]? = some x) (a : Nat) :
    (x.opened.filter fun t => t.target == a).length ≤ distinctCount (m.openActorsAt k x a) := by
  have hwf := r.1 x (List.mem_of_getElem? hx)
  have hall : ∀ t ∈ x.opened.filter (fun t => t.target == a), ∃ α,
      (w.checks[m.index k t]?).map CheckedAdd.actor = some α := by
    intro t ht
    obtain ⟨c, hc, -⟩ := m.openRecord k x t hx ((List.mem_filter.mp ht).1)
    exact ⟨c.actor, by simp [hc]⟩
  have hnd : (x.opened.filter fun t => t.target == a).Nodup :=
    List.Nodup.sublist List.filter_sublist
      (List.Pairwise.of_map Ticket.id (fun _ _ h e => h (congrArg Ticket.id e)) hwf.2.1)
  have hnd' : (m.openActorsAt k x a).Nodup := by
    refine nodup_filterMap_of hnd fun t ht u hu htu α β hα hβ => ?_
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hα
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hβ
    have e₁ : t.target = a := by simpa using (List.mem_filter.mp ht).2
    have e₂ : u.target = a := by simpa using (List.mem_filter.mp hu).2
    exact m.openActors k x t u c d hx ((List.mem_filter.mp ht).1) ((List.mem_filter.mp hu).1) htu
      (e₁.trans e₂.symm) hc hd
  unfold TicketWitnessMatch.openActorsAt at hnd' ⊢
  rw [distinctCount_of_nodup hnd', length_filterMap_of hall]
  exact Nat.le_refl _

/-! ## The budget -/

open Classical in
/-- **A sized workload meets the episode budget** (`Coherent`,
`oneOpenCheck`): at every cut, each live count's spend at the supplied
entry spend and its open tickets' literal weights total at most
`headroomIncs` maximal increments. The spend is the entry's carried, at
most its cap (`EntryFits`), when the frozen stretch reaches the entry,
plus at most one maximal increment for each of the stretch's landings,
of distinct actors; each open ticket weighs at most one maximal
increment, of distinct actors. -/
theorem episodeBudget_of_sized {C : Context} {h : History} {w : C11Witness}
    (r : CountReplay h) (m : TicketWitnessMatch C h w) (hc : Coherent w) (ho : oneOpenCheck w)
    (p : WorkloadCredits) (he : m.EntryFits p) (hs : m.Sized p) :
    EpisodeBudget literalWeight h := by
  intro x hx a v hv
  obtain ⟨k, hk⟩ := History.mem_cuts hx
  have hS := hs k x a v hk hv
  unfold TicketWitnessMatch.charge at hS
  have hwf := r.1 x hx
  have hO := Nat.le_trans
    (sum_literalWeight_le _ fun t ht => (hwf.2.2 t ((List.mem_filter.mp ht).1)).1)
    (Nat.mul_le_mul_left Layout.rcIncMax (openTickets_le r m hk a))
  have hL := Nat.mul_le_mul_left Layout.rcIncMax (landedBlocks_le r m hc ho a k)
  have hsp := spend_bound r (a := a) (E := p.entryCap (m.life 0 a))
    (fun v' hv' hf' => he a v' hv' hf') k x v hk hv
  rw [Nat.mul_add] at hS
  by_cases hf : Frozen v.rc
  · have hfk : frozenAtCut h a k := ⟨x, v, hk, hv, hf⟩
    have := hsp.2 hf
    by_cases h0 : stretchStart h a k = 0
    · rw [ite_eq_left ⟨hfk, h0⟩] at hS
      rw [ite_eq_left h0] at this
      omega
    · rw [ite_eq_right (fun h' => h0 h'.2)] at hS
      rw [ite_eq_right h0] at this
      omega
  · rw [hsp.1 hf]
    omega

open Classical in
/-- **A short history is sized**: entry caps at most `cap`, and at every
cut `cap` plus one maximal increment for each block and each open ticket
at most `headroomIncs` maximal increments. -/
theorem TicketWitnessMatch.sized_of_small {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) (p : WorkloadCredits) {cap : Nat}
    (hcap : ∀ o, p.entryCap o ≤ cap)
    (hsmall : ∀ x ∈ h.cuts, cap + Layout.rcIncMax * (h.blocks.length + x.opened.length) ≤
      headroomIncs * Layout.rcIncMax) :
    m.Sized p := by
  intro k x a v hx hv
  unfold TicketWitnessMatch.charge
  have h1 := hsmall x (List.mem_of_getElem? hx)
  have hE : (if frozenAtCut h a k ∧ stretchStart h a k = 0 then p.entryCap (m.life 0 a) else 0) ≤ cap := by
    split
    · exact hcap _
    · exact Nat.zero_le _
  have hk : k ≤ h.blocks.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    simp only [History.cuts, List.length_cons, List.length_map] at this
    omega
  have hLb : (landedBlocks h a k).length ≤ k := by
    unfold landedBlocks
    split
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · exact Nat.zero_le _
  have hL : distinctCount (m.landedActors k a) ≤ h.blocks.length :=
    Nat.le_trans (distinctCount_le _) (Nat.le_trans (List.length_filterMap_le _ _) (by omega))
  have hO : distinctCount (m.openActorsAt k x a) ≤ x.opened.length :=
    Nat.le_trans (distinctCount_le _)
      (Nat.le_trans (List.length_filterMap_le _ _) (List.length_filter_le _ _))
  have := Nat.mul_le_mul_left Layout.rcIncMax (Nat.add_le_add hL hO)
  omega

/-! ## The projection to the call's match -/

/-- The witness record of a block's ticket: an opening's at its post-cut,
a landing's at its pre-cut. -/
def TicketWitnessMatch.recordOf {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) (j : Nat) : Nat :=
  match h.blocks[j]? with
  | some b =>
      match b.motion with
      | .opens t => m.index (j + 1) t
      | .lands t => m.index j t
      | .ordinary => 0
  | none => 0

theorem TicketWitnessMatch.recordOf_opens {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) {j : Nat} {b : Block} {t : Ticket}
    (hb : h.blocks[j]? = some b) (hm : b.motion = .opens t) : m.recordOf j = m.index (j + 1) t := by
  simp only [TicketWitnessMatch.recordOf, hb, hm]

theorem TicketWitnessMatch.recordOf_lands {C : Context} {h : History} {w : C11Witness}
    (m : TicketWitnessMatch C h w) {j : Nat} {b : Block} {t : Ticket}
    (hb : h.blocks[j]? = some b) (hm : b.motion = .lands t) : m.recordOf j = m.index j t := by
  simp only [TicketWitnessMatch.recordOf, hb, hm]

/-- **An environment block keeps the call's ticket open**: another
thread's step lands only a ticket not the call's (`EnvImage`). -/
theorem Replay.callTicket_kept {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C h W s tr) {t : Ticket} (hc : t.ofCall C.tid)
    {k : Nat} {x : Snapshot} {b : Block} (hx : h.cuts[k]? = some x) (hb : h.blocks[k]? = some b)
    (hn : b.call = none) (ht : t ∈ x.opened) : t ∈ b.post.opened := by
  have hk : k < tr.length := by
    rw [← hr.2.1]; exact (List.getElem?_eq_some_iff.mp hb).1
  have himg := (hr.2.2.2.2 k x b tr[k] hx hb (List.getElem?_eq_getElem hk)).2
  have he : EnvImage C (GRunS.endW W s (tr.take k)) (RunStep.last s (tr.take k)) tr[k] b.motion := by
    rw [hn] at himg; exact himg
  have hrep := hr.1.2.2 k x b hx hb
  revert he hrep
  cases b.motion with
  | ordinary => exact fun _ hrep => by rw [hrep.1]; exact ht
  | opens u => exact fun _ hrep => by rw [hrep.1]; exact List.mem_cons_of_mem _ ht
  | lands u =>
    intro he hrep
    have hne : t ≠ u := fun e => he.2.1.1 (e ▸ hc)
    rw [hrep.1.2.1]
    exact (List.mem_erase_of_ne hne).mpr ht

/-- **The call's ticket stays open, its record kept**, across environment
blocks. -/
theorem TicketWitnessMatch.callTicket_stays {C : Context} {h : History} {W : List Nat}
    {s : RunState} {tr : List RunStep} {w : C11Witness} (m : TicketWitnessMatch C h w)
    (hr : Replay C h W s tr) {t : Ticket} (hc : t.ofCall C.tid) {j l : Nat} {x₀ : Snapshot}
    (hx₀ : h.cuts[j + 1]? = some x₀) (ht : t ∈ x₀.opened)
    (hbetween : ∀ (k : Nat) (bk : Block), j < k → k < l → h.blocks[k]? = some bk → bk.call = none) :
    ∀ d, j + 1 + d ≤ l → ∀ y, h.cuts[j + 1 + d]? = some y →
      t ∈ y.opened ∧ m.index (j + 1 + d) t = m.index (j + 1) t
  | 0, _, y, hy => by
    rw [Nat.add_zero, hx₀] at hy; cases hy
    exact ⟨ht, rfl⟩
  | d + 1, hd, y, hy => by
    obtain ⟨b, hb, rfl⟩ := History.block_of_cut (show h.cuts[j + 1 + d + 1]? = some y from hy)
    obtain ⟨y', hy'⟩ := History.cut_of_block hb
    obtain ⟨ht', hi⟩ := m.callTicket_stays hr hc hx₀ ht hbetween d (by omega) y' hy'
    have hn := hbetween (j + 1 + d) b (by omega) (by omega) hb
    have hpost := hr.callTicket_kept hc hy' hb hn ht'
    refine ⟨hpost, ?_⟩
    rw [show j + 1 + (d + 1) = j + 1 + d + 1 by omega,
      m.keep (j + 1 + d) y' b.post t hy' (History.post_cut hb) ht' hpost, hi]

/-- A call check's ticket is open at its post-cut. -/
theorem Replay.opens_post {h : History} (r : CountReplay h) {j : Nat} {b : Block} {t : Ticket}
    (hb : h.blocks[j]? = some b) (hm : b.motion = .opens t) : t ∈ b.post.opened := by
  obtain ⟨x, hx⟩ := History.cut_of_block hb
  have hrep := r.2.2 j x b hx hb
  rw [hm] at hrep
  rw [hrep.1]; exact List.mem_cons_self

/-- **The call's match from the all-ticket match** (`Replay`): the cut
fields kept, each call check's and landing's record its ticket's
(`recordOf`); a check and the call's next own step, its landing, one
record, since the environment blocks between keep the ticket open
(`Replay.callTicket_kept`) and the landing lands the call's open ticket
(`CallImage`); a check with no later own step open at every later cut,
its recorded landing after each one's modification (`openRecord`). -/
def TicketWitnessMatch.toCallWitnessMatch {C : Context} {h : History} {W : List Nat}
    {s : RunState} {tr : List RunStep} {w : C11Witness} (m : TicketWitnessMatch C h w)
    (hr : Replay C h W s tr) : CallWitnessMatch C h w where
  incarnation := m.incarnation
  birth := m.birth
  modAt := m.modAt
  record := m.recordOf
  cut := m.cut
  sameLife := m.sameLife
  modMono := m.modMono
  frozenWrites := m.frozenWrites
  check j b r t hb hl hm := by
    obtain ⟨c, hc, htg, hcall⟩ := m.opening j b t hb hm
    obtain ⟨ha, src, hs, hrc⟩ := hcall r hl
    obtain ⟨c', hc', -, hn, -⟩ := m.openRecord (j + 1) b.post t (History.post_cut hb)
      (Replay.opens_post hr.1 hb hm)
    rw [hc] at hc'; cases hc'
    exact ⟨c, src, by rw [m.recordOf_opens hb hm]; exact hc, ha, htg, hn, hs, hrc⟩
  land l b t hb hl hm := by
    obtain ⟨c, p, hc, htg, hland, hsucc, hcall⟩ := m.landing l b t hb hm
    obtain ⟨x, hx⟩ := History.cut_of_block hb
    have hrep := hr.1.2.2 l x b hx hb
    rw [hm] at hrep
    obtain ⟨c', hc', -, hn, -⟩ := m.openRecord l x t hx hrep.1.1
    rw [hc] at hc'; cases hc'
    exact ⟨c, p, by rw [m.recordOf_lands hb hm]; exact hc, hcall hl, htg, hn, hland, hsucc⟩
  pair j l bj bl r hjl hbj hlj hbl hll hbetween := by
    obtain ⟨t, hmt, hct, -⟩ := hr.check_opens hbj hlj
    obtain ⟨u, x, -, -, hmu, -, hx, -, -⟩ := hr.land_lands hbl hll
    obtain ⟨d, rfl⟩ : ∃ d, l = j + 1 + d := ⟨l - (j + 1), by omega⟩
    obtain ⟨htx, hi⟩ := m.callTicket_stays hr hct (History.post_cut hbj) (Replay.opens_post hr.1 hbj hmt)
      hbetween d (Nat.le_refl _) x hx
    obtain ⟨x', st, hx', -, himg⟩ := hr.callImage hbl hll
    rw [hx] at hx'; cases hx'
    obtain ⟨u', hu', hid⟩ := himg.1.1 t htx hct
    rw [hmu] at hu'; cases hu'
    have hrep := hr.1.2.2 _ x bl hx hbl
    rw [hmu] at hrep
    have hut := Snapshot.ticket_eq (hr.1.1 x (List.mem_of_getElem? hx)) htx hrep.1.1 hid
    rw [m.recordOf_lands hbl hmu, m.recordOf_opens hbj hmt, hut, hi]
  exitOpen j b r t c p mm hb hl hm hlast hc hland k x v hjk hx _ _ := by
    obtain ⟨t', hmt, hct, -⟩ := hr.check_opens hb hl
    rw [hm] at hmt; cases hmt
    obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j + 1), by omega⟩
    obtain ⟨htx, hi⟩ := m.callTicket_stays (l := j + 1 + d) hr hct (History.post_cut hb)
      (Replay.opens_post hr.1 hb hm) (fun k' bk h1 _ h3 => hlast k' bk h1 h3) d (Nat.le_refl _) x hx
    obtain ⟨c', hc', -, -, -, hlt⟩ := m.openRecord (j + 1 + d) x t hx htx
    rw [hi, ← m.recordOf_opens hb hm, hc] at hc'
    cases hc'
    exact hlt p mm hland

theorem TicketWitnessMatch.toCallWitnessMatch_record {C : Context} {h : History} {W : List Nat}
    {s : RunState} {tr : List RunStep} {w : C11Witness} (m : TicketWitnessMatch C h w)
    (hr : Replay C h W s tr) : (m.toCallWitnessMatch hr).record = m.recordOf := rfl

/-! ## The call's get ticket across a replay (GETWIN-2) -/

/-- The state after a step of the trace. -/
theorem RunStep.last_take_succ {s : RunState} {tr : List RunStep} {k : Nat} {st : RunStep}
    (h : tr[k]? = some st) : RunStep.last s (tr.take (k + 1)) = st.post := by
  have htake : tr.take (k + 1) = tr.take k ++ [st] := by
    rw [List.take_add_one, h]
    rfl
  rw [htake, RunStep.last_append]

/-- **An environment block keeps the call's window token**
(`OtherStepT.callWin`). -/
theorem Replay.env_callWin {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C h W s tr) {k : Nat} {b : Block}
    (hb : h.blocks[k]? = some b) (hn : b.call = none) :
    (RunStep.last s (tr.take (k + 1))).callWin = (RunStep.last s (tr.take k)).callWin := by
  obtain ⟨x, hx⟩ := History.cut_of_block hb
  have hk : k < tr.length := by
    rw [← hr.2.1]; exact (List.getElem?_eq_some_iff.mp hb).1
  have himg := (hr.2.2.2.2 k x b tr[k] hx hb (List.getElem?_eq_getElem hk)).2
  have he : EnvImage C (GRunS.endW W s (tr.take k)) (RunStep.last s (tr.take k)) tr[k] b.motion := by
    rw [hn] at himg; exact himg
  rw [RunStep.last_take_succ (List.getElem?_eq_getElem hk)]
  exact he.1.callWin

/-- **The call's get test opens its get ticket and keeps its window**: a
`.getCheck` block opens a ticket on the record of the window the token
names before it, and the token names it after (`WinGet`'s `OwnGet`: not
the opening, the token set before; not the close, which erases a record
where the test replaces one). -/
theorem Replay.getCheck_win {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C h W s tr) {j : Nat} {b : Block}
    (hb : h.blocks[j]? = some b) (hl : b.call = some .getCheck) :
    ∃ t x l, b.motion = .opens t ∧ t.record = .refGet x t.target .checked l ∧
      (RunStep.last s (tr.take j)).callWin = some x ∧
      (RunStep.last s (tr.take (j + 1))).callWin = some x := by
  obtain ⟨y, st, -, hst, hi⟩ := hr.callImage hb hl
  rw [RunStep.last_take_succ hst]
  revert hi
  cases b.motion with
  | ordinary => exact fun hi => hi.2.elim
  | lands t => exact fun hi => hi.2.elim
  | opens t =>
    intro hi
    obtain ⟨-, ⟨x, l, hrec, hw, -, hpend⟩, -⟩ := hi.2
    obtain ⟨x', w, og⟩ := hi.1.2.2 (.inl (by rw [hw]; rfl))
    refine ⟨t, x, l, rfl, hrec, hw, ?_⟩
    rcases og.phase with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨-, -, -, l', hm, hpe, -⟩
    · rw [hw] at h1; cases h1
    · rw [hw] at h1; cases h1; exact h2
    · exfalso
      have e := congrArg List.length (hpend.symm.trans hpe)
      rw [List.length_map, List.length_erase_of_mem hm] at e
      have := List.length_pos_of_mem hm
      omega

/-- **An environment block keeps the call's get ticket open**, while the
token names its window: another thread's step lands no ticket of the
call's get (`EnvImage`). -/
theorem Replay.callGetTicket_kept {C : Context} {h : History} {W : List Nat} {s : RunState}
    {tr : List RunStep} (hr : Replay C h W s tr) {t : Ticket} {x₀ : Nat} {l₀ : Lender}
    (hrec : t.record = .refGet x₀ t.target .checked l₀) {k : Nat} {x : Snapshot} {b : Block}
    (hx : h.cuts[k]? = some x) (hb : h.blocks[k]? = some b) (hn : b.call = none)
    (hw : (RunStep.last s (tr.take k)).callWin = some x₀) (ht : t ∈ x.opened) :
    t ∈ b.post.opened := by
  have hk : k < tr.length := by
    rw [← hr.2.1]; exact (List.getElem?_eq_some_iff.mp hb).1
  have himg := (hr.2.2.2.2 k x b tr[k] hx hb (List.getElem?_eq_getElem hk)).2
  have he : EnvImage C (GRunS.endW W s (tr.take k)) (RunStep.last s (tr.take k)) tr[k] b.motion := by
    rw [hn] at himg; exact himg
  have hg : t.ofCallGet (RunStep.last s (tr.take k)) := ⟨x₀, l₀, hrec, hw⟩
  have hrep := hr.1.2.2 k x b hx hb
  revert he hrep
  cases b.motion with
  | ordinary => exact fun _ hrep => by rw [hrep.1]; exact ht
  | opens u => exact fun _ hrep => by rw [hrep.1]; exact List.mem_cons_of_mem _ ht
  | lands u =>
    intro he hrep
    have hne : t ≠ u := fun e => he.2.1.2 (e ▸ hg)
    rw [hrep.1.2.1]
    exact (List.mem_erase_of_ne hne).mpr ht

/-- **The call's get ticket stays open, its record and the token kept**,
across environment blocks. -/
theorem TicketWitnessMatch.callGetTicket_stays {C : Context} {h : History} {W : List Nat}
    {s : RunState} {tr : List RunStep} {w : C11Witness} (m : TicketWitnessMatch C h w)
    (hr : Replay C h W s tr) {t : Ticket} {x₀ : Nat} {l₀ : Lender}
    (hrec : t.record = .refGet x₀ t.target .checked l₀) {j l : Nat} {y₀ : Snapshot}
    (hy₀ : h.cuts[j + 1]? = some y₀) (ht : t ∈ y₀.opened)
    (hw : (RunStep.last s (tr.take (j + 1))).callWin = some x₀)
    (hbetween : ∀ (k : Nat) (bk : Block), j < k → k < l → h.blocks[k]? = some bk → bk.call = none) :
    ∀ d, j + 1 + d ≤ l → ∀ y, h.cuts[j + 1 + d]? = some y →
      t ∈ y.opened ∧ m.index (j + 1 + d) t = m.index (j + 1) t ∧
        (RunStep.last s (tr.take (j + 1 + d))).callWin = some x₀
  | 0, _, y, hy => by
    rw [Nat.add_zero, hy₀] at hy; cases hy
    exact ⟨ht, rfl, hw⟩
  | d + 1, hd, y, hy => by
    obtain ⟨b, hb, rfl⟩ := History.block_of_cut (show h.cuts[j + 1 + d + 1]? = some y from hy)
    obtain ⟨y', hy'⟩ := History.cut_of_block hb
    obtain ⟨ht', hi, hw'⟩ := m.callGetTicket_stays hr hrec hy₀ ht hw hbetween d (by omega) y' hy'
    have hn := hbetween (j + 1 + d) b (by omega) (by omega) hb
    have hpost := hr.callGetTicket_kept hrec hy' hb hn hw' ht'
    refine ⟨hpost, ?_, ?_⟩
    · rw [show j + 1 + (d + 1) = j + 1 + d + 1 by omega,
        m.keep (j + 1 + d) y' b.post t hy' (History.post_cut hb) ht' hpost, hi]
    · rw [show j + 1 + (d + 1) = j + 1 + d + 1 by omega, hr.env_callWin hb hn]
      exact hw'

/-- **The projection with the call's get** (`Replay`): the call's match
(`toCallWitnessMatch`), and the call's get's test and landing recorded as
the call's actor's, at the records `toCallWitnessMatch` assigns, with the
lifetime, amount and RMW `opening`, `openRecord` and `landing` give; the
test and the call's next own step, its landing, one record, and an
unlanded test's record landed after every later cut's modification: the
test keeps the call's window (`Replay.getCheck_win`), so while the
environment steps the token still names it (`OtherStepT.callWin`) and no
environment block lands the ticket (`Replay.callGetTicket_kept`); the
call's next own step lands it (`CallImage`'s first clause), with its
record kept (`keep`). -/
def TicketWitnessMatchGet.toCallWitnessMatchGet {C : Context} {h : History} {W : List Nat}
    {s : RunState} {tr : List RunStep} {w : C11Witness} (m : TicketWitnessMatchGet C h w)
    (hr : Replay C h W s tr) : CallWitnessMatchGet C h w where
  toCallWitnessMatch := m.toTicketWitnessMatch.toCallWitnessMatch hr
  getCheck j b t hb hl hm := by
    obtain ⟨c, hc, htg, -⟩ := m.opening j b t hb hm
    obtain ⟨c', hc', -, hn, -⟩ := m.openRecord (j + 1) b.post t (History.post_cut hb)
      (Replay.opens_post hr.1 hb hm)
    rw [hc] at hc'; cases hc'
    refine ⟨c, ?_, m.getOpening j b t c hb hl hm hc, htg, hn⟩
    show w.checks[m.toTicketWitnessMatch.recordOf j]? = some c
    rw [m.toTicketWitnessMatch.recordOf_opens hb hm]; exact hc
  getLand l b t hb hl hm := by
    obtain ⟨c, p, hc, htg, hland, hsucc, -⟩ := m.landing l b t hb hm
    obtain ⟨x, hx⟩ := History.cut_of_block hb
    have hrep := hr.1.2.2 l x b hx hb
    rw [hm] at hrep
    obtain ⟨c', hc', -, hn, -⟩ := m.openRecord l x t hx hrep.1.1
    rw [hc] at hc'; cases hc'
    refine ⟨c, p, ?_, m.getLanding l b t c hb hl hm hc, htg, hn, hland, hsucc⟩
    show w.checks[m.toTicketWitnessMatch.recordOf l]? = some c
    rw [m.toTicketWitnessMatch.recordOf_lands hb hm]; exact hc
  getPair j l bj bl hjl hbj hlj hbl hll hbetween := by
    obtain ⟨t, x₀, l₀, hmt, hrec, -, hw⟩ := hr.getCheck_win hbj hlj
    obtain ⟨x, st, hx, -, himg⟩ := hr.callImage hbl hll
    obtain ⟨d, rfl⟩ : ∃ d, l = j + 1 + d := ⟨l - (j + 1), by omega⟩
    obtain ⟨htx, hi, hwl⟩ := m.toTicketWitnessMatch.callGetTicket_stays hr hrec (History.post_cut hbj)
      (Replay.opens_post hr.1 hbj hmt) hw hbetween d (Nat.le_refl _) x hx
    have hg : t.ofCallGet (RunStep.last s (tr.take (j + 1 + d))) := ⟨x₀, l₀, hrec, hwl⟩
    obtain ⟨u, hmu, hid⟩ := himg.1.2.1 t htx hg
    have hrep := hr.1.2.2 _ x bl hx hbl
    rw [hmu] at hrep
    have hut := Snapshot.ticket_eq (hr.1.1 x (List.mem_of_getElem? hx)) htx hrep.1.1 hid
    show m.toTicketWitnessMatch.recordOf (j + 1 + d) = m.toTicketWitnessMatch.recordOf j
    rw [m.toTicketWitnessMatch.recordOf_lands hbl hmu, m.toTicketWitnessMatch.recordOf_opens hbj hmt,
      hut, hi]
  getExitOpen j b t c p mm hb hl hm hlast hc hland k x v hjk hx _ _ := by
    obtain ⟨t', x₀, l₀, hmt, hrec, -, hw⟩ := hr.getCheck_win hb hl
    rw [hm] at hmt; cases hmt
    obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j + 1), by omega⟩
    obtain ⟨htx, hi, -⟩ := m.toTicketWitnessMatch.callGetTicket_stays (l := j + 1 + d) hr hrec
      (History.post_cut hb) (Replay.opens_post hr.1 hb hm) hw
      (fun k' bk h1 _ h3 => hlast k' bk h1 h3) d (Nat.le_refl _) x hx
    obtain ⟨c', hc', -, -, -, hlt⟩ := m.openRecord (j + 1 + d) x t hx htx
    have hc0 : w.checks[m.toTicketWitnessMatch.recordOf j]? = some c := hc
    rw [hi, ← m.toTicketWitnessMatch.recordOf_opens hb hm, hc0] at hc'
    cases hc'
    exact hlt p mm hland

theorem TicketWitnessMatchGet.toCallWitnessMatchGet_base {C : Context} {h : History}
    {W : List Nat} {s : RunState} {tr : List RunStep} {w : C11Witness}
    (m : TicketWitnessMatchGet C h w) (hr : Replay C h W s tr) :
    (m.toCallWitnessMatchGet hr).toCallWitnessMatch = m.toTicketWitnessMatch.toCallWitnessMatch hr :=
  rfl

end EpisodeReplay
end LeanObjectModel
