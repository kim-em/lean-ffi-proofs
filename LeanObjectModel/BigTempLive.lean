/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigTempHolders

/-!
# A big-number call's temporaries at a live shared count (milestone 5)

`BigTemp.lean` erases a big-number call's temporary references to an
argument frozen through the call (`BigTempQuiet`). This file covers an
argument at any count, a live shared one included, by recording what
each temporary step did rather than assuming what it found.

A temporary step's effect depends only on the count it finds, as the RC
primitives' do (`incRefN`, `decRef`; `Prim.incRefN` and
`Prim.decRefLive` record their skips so):

| found                         | `lean_inc`              | `lean_dec`              |
|-------------------------------|-------------------------|-------------------------|
| live (`.mt`)                  | writes, no entry        | writes, no entry        |
| sticky-drop (`.mtStickyDrop`) | writes, no entry        | skips, a `skippedDrop`  |
| frozen (`.mtFrozen`)          | skips, a `skippedInc`   | skips, a `skippedDrop`  |

Between a temporary's increment and its drop, other threads' increments
can carry a live count into the sticky-drop band (in the whole-primitive
model too: `MtMove` lowers a live count freely). The increment then
wrote and the drop skips: the count keeps the increment, and no later
step takes it back (in the band a drop writes nothing, and the count
leaves the band upwards only by drops checked above it). That is
`lean.h`'s design: a sticky count leaks. The pair does not cancel; its
net effect is the drop's `skippedDrop`, which accounts for the leaked
increment, and erasing that entry is unsound (the invariant breaks by
one: `tests/LeanObjectModelTests/BigTemp.lean`). So the model states the
skip faithfully, and the erasure holds up to that residue:

- `tempEntry a rc b`, the entries a temporary step records at the count
  `rc` it finds, by the functions the RC primitives' ledgers use
  (`incSkipped` for an increment, the live drop's skip for a drop), and
  `tempLogSkips a log`, those of a log of temporary steps, each with its
  logged count (trusted definitions, docs/TRUST.md);
- `BigTempLive a win stored`, the window assumption at any count
  (trusted): per state, the argument an object off the deletion list,
  the temporaries a `TempWord`, private as in `BigTempQuiet`, and the
  ledger, up to order, the other entries followed by the temporaries'
  `tempLogSkips`. That each log entry is attributable to a temporary step
  of the call's, recording the entries that step recorded, is part of the
  assumption (the attribution: the predicate on states cannot check it),
  as in `BigTempQuiet`. For `TempRun`, the whole-primitive model, each
  logged count is moreover the one the call's own step found;
  `TempRunS.bigTempLive`, over the split steps, supplies instead a
  representative count of each retain's effect (`TempEv.toLog`), not the
  value its test read, so there only the entries and the kinds are the
  step's. Nothing is assumed of how the counts move between the steps;
- `TempRun`, a labelled run of `RelySteps.lean`'s whole-primitive model
  (trusted): the call's own steps and the other threads', the call's
  temporary steps on `a` labelled and logged with the counts they found,
  indexed by the call's holders (objects of its own in which it has
  stored temporaries: stored by an adoption, taken back by a
  retirement, or dropped with the holder, `decLog`) and the temporaries
  it holds directly.

What is proved:
- each step's accounting (`tempEntry_accounts`: the raw count moves by
  the reference taken or given up plus the entry's weight) and the table
  above (`tempEntry_mt`, `tempEntry_stickyDrop`, `tempEntry_frozen`;
  `tempLogSkips_frozen`: at a frozen count, `tempSkips`), and the
  primitives' ledgers (`tempEntry_inc`, `tempEntry_dec`);
- the projection of a state at any count (`RunState.tempLiveProject`):
  completed pairs of skips erased, and held temporaries erased against
  the remaining `skippedInc` entries, the residue kept; the invariant, the
  discipline's partition, `StaleOnly` of other objects and `Accessible`
  unaffected, the headroom bound, the drops' ledger conditions and the
  `skipped` clause carried to the projection, and back under conditions
  that hold at a frozen count, where it recovers `BigTempQuiet.project`'s
  conclusions;
- every state of a `BigTempLive` window meets its premises
  (`BigTempLive.project`), and at the call's boundary the residue is the
  skips' signed surplus, not erasable (`BigTempLive.boundary`);
- `BigTempQuiet` implies `BigTempLive` (`BigTempQuiet.toLive`), and a
  labelled run from a state of the discipline gives it
  (`TempRun.bigTempLive`, each state's stored temporaries in the run's
  holders, which every step keeps the call's exclusively, `TempRun.inv`,
  `BigTempHolders.lean`), so the attribution is derived in the
  whole-primitive model; at a run's end, `TempRun.boundary`. The
  residue's sign is `BigTempSign.lean`'s.

`BigTempRuns.lean` places the contracts' own runs (`SharedBig.ownRun`,
`BigResult.ownRun`) in labelled runs.
-/

@[expose] public section

namespace LeanObjectModel

variable {Ψ : RetPolicy}

/-! ## What a temporary step records -/

/-- The entries a temporary step on `a` (`true` an increment,
`lean_inc_ref`; `false` a drop, `lean_dec_ref`) records at the count `rc`
it finds, as the RC primitives record them: an increment the skips of
`incSkipped rc 1` (`Prim.incRefN`'s ledger, one `skippedInc` at a frozen
count, none elsewhere), a drop one `skippedDrop` when it leaves a raw
count as it is (`Prim.decRefLive`'s ledger: at a sticky-drop or frozen
count). -/
def tempEntry (a : Nat) (rc : Int) (b : Bool) : List InFlight :=
  if b then List.replicate (incSkipped rc 1) (.skippedInc a)
  else if (rawCount rc).isSome ∧ decRef rc = some rc then [.skippedDrop a] else []

/-- The entries the temporary steps `log` on `a` record, each step with
its logged count. -/
def tempLogSkips (a : Nat) (log : List (Bool × Int)) : List InFlight :=
  log.flatMap fun e => tempEntry a e.2 e.1

/-- **The window assumption for a big-number call at any count**
(trusted, docs/TRUST.md), over the states `win` of the call's run, each
with the temporary steps the call has made on `a` by then, each with a
logged count (`p.2`: its temporary references alone, not a
reference it keeps or returns, which its contract records, `SharedBig`;
a `TempWord`, so never more drops than increments):
- `a` is an object outside the deletion worklist, at any count;
- the temporaries are private, as in `BigTempQuiet`: the ones open are
  among the call's own references (`mine`) or stored in objects the call
  holds exclusively (`stored p`, the owning edges to `a` from them at
  most the open temporaries);
- the ledger is, up to order, the other entries followed by the
  temporaries' (`tempLogSkips`).
That each log entry is attributable to a temporary step of the call's,
recording the entries that step recorded, so that these entries are the
call's own steps' and not another thread's alike ones, is part of the
assumption (the attribution): the predicate on states cannot check it.
For `TempRun`, the whole-primitive model, each logged count is moreover
the one the call's own step found; `TempRunS.bigTempLive`, over the split
steps, supplies instead a representative count of each retain's effect
(`TempEv.toLog`), not the value its test read, so there only the entries
and the kinds are the step's. Nothing is assumed of how other threads
move the count between the steps: a live count carried into the
sticky-drop band between an increment and its drop is in the window, the
drop logged at the count it found and its skip recorded. -/
def BigTempLive (a : Nat) (win : List (RunState × List (Bool × Int)))
    (stored : RunState × List (Bool × Int) → List Nat) : Prop :=
  ∀ p ∈ win,
    (p.1.g.V.heap a).isSome ∧ a ∉ p.1.g.D ∧
    TempWord (p.2.map Prod.fst) ∧
    ((stored p).Nodup ∧
      (∀ q ∈ stored p, GlobalExclusive p.1.g.V.heap p.1.g.held p.1.mine p.1.g.L q) ∧
      ownedEdgesFrom p.1.g.V.heap p.1.g.L (stored p) a ≤ (tempExcess (p.2.map Prod.fst)).toNat ∧
      (tempExcess (p.2.map Prod.fst)).toNat ≤
        p.1.mine a + ownedEdgesFrom p.1.g.V.heap p.1.g.L (stored p) a) ∧
    ∃ L₀, p.1.g.L.Perm (L₀ ++ tempLogSkips a p.2)

/-- `k` successive drops of a count `rc` (a deletion's drops of its `k`
slots to one child, `decN`), each with the count it found: the `j`-th
finds `decN rc j`. Meaningful when all `k` drops occur, `decN rc k` a
count (`TempRun.dropStored` asks the child to survive them and more);
past a drop that frees, the `getD 0` stands for no drop. -/
def decLog (rc : Int) (k : Nat) : List (Bool × Int) :=
  (List.range k).map fun j => (false, (decN rc j).getD 0)

/-- **A labelled run of a call among other threads, its temporary steps
on `a` named** (trusted, docs/TRUST.md): a run of the call's own steps
(`OwnStep`) and the other threads' (`OtherStep`), from `s₀`, in which
the steps that are the call's temporary references to `a` are labelled
and logged, each with the count it found. The run is indexed by the
call's holders `S` (objects of its own in which it has stored
temporaries; `[]` and `0` at the start of a call's run) and by the
number `n` of open temporaries it holds directly:
- `inc`: the call's `lean_inc` of `a` (it consumes nothing and produces
  one reference to `a`), the count of `a` moved to `incRefN rc 1` and
  nothing else of the heap changed, its ledger the one before followed
  by what the increment records at the count `rc` it found (`tempEntry`,
  `Prim.incRefN`'s with `n = 1`); one more held temporary;
- `dec`: the call's `lean_dec` of a temporary it holds (it consumes one
  reference to `a` and produces nothing), a drop that frees nothing: the
  count moved to `decRef rc`, nothing else of the heap changed, its
  ledger followed by what the drop records (`tempEntry`,
  `Prim.decRefLive`'s); one fewer;
- `own`: any other step of the call that consumes no reference to `a`
  and leaves every holder as it is (consumes and produces no reference
  to it, its heap entry unchanged): the contract's own steps (a
  big-number primitive borrows its arguments, and a shared result's
  `lean_inc` produces one);
- `env`: another thread's step;
- `store`: the call stores `k` of its held temporaries, at least one,
  in a new object `q` of its own (an `AllocStep`, which with `q` absent
  before and an object after is `AllocStep.adopt`; at the count 1, the
  step consuming the references `q`'s slots hold and producing the one
  to `q`, nothing else of the heap or the ledger changed, so the
  references move into the slots and none is dropped or acquired: a
  primitive's copy, which retains the slots and drops what it consumed,
  is not one), `k` its slots to `a`, none of `q`'s slots to a holder;
  `q` becomes a holder;
- `retire`: the call takes the references stored in a holder `q` back
  (`AllocStep.retire`'s effect: `q`'s reference consumed, `q` gone, its
  slots' references produced), every other holder left as it is; its
  `k` slots to `a` become held temporaries;
- `dropStored`: the call drops a holder `q` (`lean_dec` of `q`, one
  `Prim.decRef` deleting it): `q`'s reference consumed and none
  produced, `q` gone, every other holder left as it is, `q` with a slot
  to `a` (so the step is no retirement, which produces the slots'
  references), and the count of
  `a` moved by `q`'s `k` slots to it and by `m` drops from other objects
  the deletion frees (`decN`, as `Deletion.survivors` counts every freed
  object's edges), the `k` direct drops logged as temporary drops
  (`decLog`, the `j`-th at `decN rc j`: the deletion's loop drops all of
  the object it frees' slots before it pops a descendant, `delLoop`,
  `decChildren`, so `q`'s direct drops come first, at the successive
  counts from `rc`, and the descendants' after them), their entries
  among the step's new ones (the
  deletion's further entries, those of its other children and the
  descendants' drops of `a`, are not temporaries of the call's and stay
  in `L₀`).
The labels are the attribution `BigTempLive` assumes; here they are part
of the run, and `TempRun.bigTempLive` derives the window assumption from
them. That the runtime's run of a big-number call is such a run, its
temporaries the steps labelled, is the trusted part, and it is limited
to executions representable as whole primitives: it does not follow
from the runtime premises. Two threads can both check a count at
`LEAN_RC_STICKY + 1` before either increment commits, and both write,
while in either whole-primitive order the second finds
`LEAN_RC_STICKY` and skips; such an execution is not a `TempRun`
(the atomic model, `RCEnvStep`, splits the check from the commit). An `OwnStep` changes
no single-threaded object the caller protects, so for a protected `a`
this models a multi-threaded (or persistent) argument; a protected
single-threaded one, whose temporaries write its count, is outside it
(the state-level `BigTempLive` admits any count). -/
inductive TempRun (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (a : Nat) (s₀ : RunState)
    (S₀ : List Nat) (n₀ : Nat) : List (Bool × Int) → List Nat → Nat → RunState → Prop
  | done : TempRun A Ψ Q hf a s₀ S₀ n₀ [] S₀ n₀ s₀
  | inc {log : List (Bool × Int)} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat}
      {o : Obj} :
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s → OwnStep A Ψ Q hf c p s s' → (∀ q, c q = 0) →
      (∀ q, p q = single a q) →
      s.g.V.heap a = some o → s'.g.V.heap = s.g.V.heap.setRc a (incRefN o.1.rc 1) →
      s'.g.L = s.g.L ++ tempEntry a o.1.rc true →
      TempRun A Ψ Q hf a s₀ S₀ n₀ (log ++ [(true, o.1.rc)]) S (n + 1) s'
  | dec {log : List (Bool × Int)} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat}
      {o : Obj} :
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S (n + 1) s → OwnStep A Ψ Q hf c p s s' →
      (∀ q, c q = single a q) → (∀ q, p q = 0) →
      s.g.V.heap a = some o → (∃ rc', decRef o.1.rc = some rc' ∧ s'.g.V.heap = s.g.V.heap.setRc a rc') →
      s'.g.L = s.g.L ++ tempEntry a o.1.rc false →
      TempRun A Ψ Q hf a s₀ S₀ n₀ (log ++ [(false, o.1.rc)]) S n s'
  | own {log : List (Bool × Int)} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat} :
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s → OwnStep A Ψ Q hf c p s s' → c a = 0 →
      (∀ q ∈ S, c q = 0 ∧ p q = 0 ∧ s'.g.V.heap q = s.g.V.heap q) →
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s'
  | env {log : List (Bool × Int)} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat} :
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s → OtherStep A Ψ Q hf c p s s' →
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s'
  | store {log : List (Bool × Int)} {S : List Nat} {n k q : Nat} {s s' : RunState}
      {c p : Nat → Nat} {o' : Obj} :
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S (n + k) s → OwnStep A Ψ Q hf c p s s' →
      AllocStep A c p s.g s'.g → q ≠ a →
      s.g.V.heap q = none → s'.g.V.heap q = some o' → o'.1.rc = 1 →
      (∀ y, c y = o'.2.refs.count y) → (∀ y, p y = single q y) → o'.2.refs.count a = k → 0 < k →
      (∀ x, x ≠ q → s'.g.V.heap x = s.g.V.heap x) → s'.g.L = s.g.L → (∀ q' ∈ S, c q' = 0) →
      TempRun A Ψ Q hf a s₀ S₀ n₀ log (q :: S) n s'
  | retire {log : List (Bool × Int)} {S : List Nat} {n q : Nat} {s s' : RunState}
      {c p : Nat → Nat} {o : Obj} :
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s → OwnStep A Ψ Q hf c p s s' → q ∈ S →
      (∀ y, c y = single q y) → s.g.V.heap q = some o → s'.g.V.heap q = none →
      (∀ y, p y = o.2.refs.count y) → (∀ q' ∈ S, q' ≠ q → s'.g.V.heap q' = s.g.V.heap q') →
      TempRun A Ψ Q hf a s₀ S₀ n₀ log (S.erase q) (n + o.2.refs.count a) s'
  | dropStored {log : List (Bool × Int)} {S : List Nat} {n q : Nat} {s s' : RunState}
      {c p : Nat → Nat} {o oa : Obj} :
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s → OwnStep A Ψ Q hf c p s s' → q ∈ S →
      (∀ y, c y = single q y) → (∀ y, p y = 0) → s.g.V.heap q = some o → s'.g.V.heap q = none →
      0 < o.2.refs.count a →
      (∀ q' ∈ S, q' ≠ q → s'.g.V.heap q' = s.g.V.heap q') →
      s.g.V.heap a = some oa →
      (∃ oa' m, s'.g.V.heap a = some oa' ∧ decN oa.1.rc (o.2.refs.count a + m) = some oa'.1.rc) →
      (∃ L₂, s'.g.L = s.g.L ++ L₂ ∧
        ∀ y, (tempLogSkips a (decLog oa.1.rc (o.2.refs.count a))).count y ≤ L₂.count y) →
      TempRun A Ψ Q hf a s₀ S₀ n₀ (log ++ decLog oa.1.rc (o.2.refs.count a)) (S.erase q) n s'

/-! ## The entries by band -/

theorem tempEntry_mem {a : Nat} {rc : Int} {b : Bool} {x : InFlight} (hx : x ∈ tempEntry a rc b) :
    x = if b then .skippedInc a else .skippedDrop a := by
  unfold tempEntry at hx
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hx ⊢
    split at hx
    · exact List.mem_singleton.mp hx
    · cases hx
  · simp only [ite_true] at hx ⊢
    exact (List.mem_replicate.mp hx).2

theorem mem_tempLogSkips {a : Nat} {log : List (Bool × Int)} {x : InFlight}
    (hx : x ∈ tempLogSkips a log) : x = .skippedInc a ∨ x = .skippedDrop a := by
  simp only [tempLogSkips, List.mem_flatMap] at hx
  obtain ⟨⟨b, rc⟩, -, he⟩ := hx
  have := tempEntry_mem he
  cases b
  · exact .inr this
  · exact .inl this

theorem tempLogSkips_append (a : Nat) (l l' : List (Bool × Int)) :
    tempLogSkips a (l ++ l') = tempLogSkips a l ++ tempLogSkips a l' := by
  simp [tempLogSkips, List.flatMap_append]

theorem tempLogSkips_singleton (a : Nat) (b : Bool) (rc : Int) :
    tempLogSkips a [(b, rc)] = tempEntry a rc b := by
  simp [tempLogSkips]

/-- A temporary increment records what `Prim.incRefN` with `n = 1`
records. -/
theorem tempEntry_inc (a : Nat) (rc : Int) :
    tempEntry a rc true = List.replicate (incSkipped rc 1) (.skippedInc a) := by
  simp [tempEntry]

/-- A temporary drop records what `Prim.decRefLive` records. -/
theorem tempEntry_dec (a : Nat) {rc rc' : Int} (h : decRef rc = some rc') :
    tempEntry a rc false = if (rawCount rc).isSome ∧ rc' = rc then [.skippedDrop a] else [] := by
  simp only [tempEntry, Bool.false_eq_true, ite_false, h, Option.some.injEq]

theorem rcKind_mt_bounds {rc : Int} {n : Nat} (h : rcKind rc = .mt n) :
    Layout.rcStickyDrop < rc ∧ rc < 0 := by
  unfold rcKind at h
  by_cases h1 : 0 < rc
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true h1))] at h; cases h
  rw [(ite_eq_right_of_eq_false _ _ (eq_false h1))] at h
  by_cases h2 : rc = 0
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true h2))] at h; cases h
  rw [(ite_eq_right_of_eq_false _ _ (eq_false h2))] at h
  by_cases h3 : Layout.rcStickyDrop < rc
  · exact ⟨h3, by omega⟩
  rw [(ite_eq_right_of_eq_false _ _ (eq_false h3))] at h
  split at h
  · cases h
  · split at h <;> cases h

theorem rcKind_stickyDrop_bounds {rc : Int} (h : rcKind rc = .mtStickyDrop) :
    Layout.rcSticky < rc ∧ rc ≤ Layout.rcStickyDrop := by
  unfold rcKind at h
  by_cases h1 : 0 < rc
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true h1))] at h; cases h
  rw [(ite_eq_right_of_eq_false _ _ (eq_false h1))] at h
  by_cases h2 : rc = 0
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true h2))] at h; cases h
  rw [(ite_eq_right_of_eq_false _ _ (eq_false h2))] at h
  by_cases h3 : Layout.rcStickyDrop < rc
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true h3))] at h; cases h
  rw [(ite_eq_right_of_eq_false _ _ (eq_false h3))] at h
  by_cases h4 : Layout.rcSticky < rc
  · exact ⟨h4, by omega⟩
  rw [(ite_eq_right_of_eq_false _ _ (eq_false h4))] at h
  split at h <;> cases h

/-- An increment above `LEAN_RC_STICKY` (live or sticky-drop) writes and
skips nothing. -/
theorem incSkipped_unstuck {rc : Int} (h0 : rc < 0) (h1 : Layout.rcSticky < rc) :
    incSkipped rc 1 = 0 := by
  have hT : Layout.rcSticky = -2 ^ 31 + 0x10000000 := rfl
  have hS : Layout.rcStuckSt = -2 ^ 31 + 0x10000 := rfl
  have hu : isUnstuckMt rc = true := by
    simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h0, h1⟩
  have hi : incRefN rc 1 = rc - 1 := by
    rw [incRefN_one, (ite_eq_right_of_eq_false _ _ (eq_false (by omega))), (ite_eq_left_of_eq_true _ _ (eq_true hu))]; exact wrap32_id (by omega) (by omega)
  simp only [incSkipped, hi, rawCount_neg h0 (by omega), rawCount_neg (show rc - 1 < 0 by omega)
    (by omega)]
  omega

/-- **At a live count a temporary step records nothing**: it writes. -/
theorem tempEntry_mt (a : Nat) {rc : Int} {n : Nat} (h : rcKind rc = .mt n) (b : Bool) :
    tempEntry a rc b = [] := by
  obtain ⟨h1, h0⟩ := rcKind_mt_bounds h
  have hsd : Layout.rcSticky < Layout.rcStickyDrop := by decide
  cases b
  · simp only [tempEntry, Bool.false_eq_true, ite_false]
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨-, hd⟩
    simp only [decRef, (ite_eq_right_of_eq_false _ _ (eq_false (show ¬ 1 < rc by omega))), (ite_eq_left_of_eq_true _ _ (eq_true (show rc ≠ 0 by omega))), decRefCold,
      (ite_eq_left_of_eq_true _ _ (eq_true (show rc ≠ 1 by omega))), (ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop) by omega)))] at hd
    split at hd
    · simp only [Option.some.injEq] at hd; omega
    · cases hd
  · rw [tempEntry_inc, incSkipped_unstuck h0 (by omega)]; rfl

/-- **At a sticky-drop count an increment writes and a drop skips.** -/
theorem tempEntry_stickyDrop (a : Nat) {rc : Int} (h : rcKind rc = .mtStickyDrop) (b : Bool) :
    tempEntry a rc b = if b then [] else [.skippedDrop a] := by
  obtain ⟨h1, h2⟩ := rcKind_stickyDrop_bounds h
  have hT : Layout.rcSticky = -2 ^ 31 + 0x10000000 := rfl
  have hS : Layout.rcStuckSt = -2 ^ 31 + 0x10000 := rfl
  have hD : Layout.rcStickyDrop = -2 ^ 31 + 0x20000000 := rfl
  cases b
  · simp only [tempEntry, Bool.false_eq_true, ite_false]
    refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
    refine ⟨by rw [rawCount_neg (by omega) (by omega)]; rfl, ?_⟩
    simp only [decRef, (ite_eq_right_of_eq_false _ _ (eq_false (show ¬ 1 < rc by omega))), (ite_eq_left_of_eq_true _ _ (eq_true (show rc ≠ 0 by omega))), decRefCold,
      (ite_eq_left_of_eq_true _ _ (eq_true (show rc ≠ 1 by omega))), (ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop by omega)))]
  · rw [tempEntry_inc, incSkipped_unstuck (by omega) h1]; rfl

/-- **At a frozen count each temporary step skips**, recording
`tempSkips`'s entry. -/
theorem tempEntry_frozen (a : Nat) {rc : Int} (h : rcKind rc = .mtFrozen) (b : Bool) :
    tempEntry a rc b = [if b then .skippedInc a else .skippedDrop a] := by
  cases b
  · have hd := tempStep_frozen h false
    simp only [tempStep, Option.bind_some, Bool.false_eq_true, ite_false] at hd
    simp only [tempEntry, Bool.false_eq_true, ite_false, (ite_eq_left_of_eq_true _ _ (eq_true (And.intro (rawCount_frozen h) hd)))]
  · rw [tempEntry_inc, incSkipped_frozen h]; rfl

theorem tempLogSkips_frozen (a : Nat) {log : List (Bool × Int)}
    (h : ∀ e ∈ log, rcKind e.2 = .mtFrozen) : tempLogSkips a log = tempSkips a (log.map Prod.fst) := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    have he := h e (List.mem_cons_self ..)
    rw [show e :: log = [e] ++ log from rfl, tempLogSkips_append, ih fun e' h' => h e' (List.mem_cons_of_mem _ h')]
    obtain ⟨b, rc⟩ := e
    rw [tempLogSkips_singleton, tempEntry_frozen a he]
    simp [tempSkips]

/-- **Each temporary step is accounted for exactly**: wherever the count
it finds and the one it leaves are raw (`rawCount`), the raw count moves
by the reference the step takes (`+1`) or gives up (`-1`) plus the
weight of what it records: an increment that writes moves it by one and
records nothing; one that skips leaves it and records a `skippedInc`
(weight `-1`); likewise a drop, its skip a `skippedDrop` (weight `+1`). -/
theorem tempEntry_accounts (a : Nat) {rc rc' : Int} {m m' : Nat} {b : Bool} (hr : RcRange rc)
    (hm : rawCount rc = some m) (hs : tempStep (some rc) b = some rc') (hm' : rawCount rc' = some m') :
    (m' : Int) - m = (if b then 1 else -1) + ledgerAt (tempEntry a rc b) a := by
  cases b
  · simp only [tempStep, Option.bind_some, Bool.false_eq_true, ite_false] at hs
    rw [tempEntry_dec a hs]
    by_cases e : rc' = rc
    · subst e
      rw [hm] at hm'; cases hm'
      simp [hm, ledgerAt_cons, ledgerAt_nil, InFlight.target, InFlight.weight]
    · simp only [e, and_false, ite_false, ledgerAt_nil, Bool.false_eq_true]
      have hD : Layout.rcStickyDrop = -2 ^ 31 + 0x20000000 := rfl
      have key : (rc' = rc - 1 ∧ 1 < rc) ∨ (rc' = rc + 1 ∧ rc < 0) ∨ rc' = rc := by
        unfold decRef decRefCold at hs
        split at hs
        · cases hs; omega
        split at hs
        · split at hs
          · split at hs
            · cases hs; omega
            · split at hs
              · cases hs; omega
              · cases hs
          · cases hs
        · cases hs; omega
      rcases rawCount_some hm with ⟨h0, hn⟩ | ⟨h0, h1, hn⟩ <;>
        rcases rawCount_some hm' with ⟨h0', hn'⟩ | ⟨h0', h1', hn'⟩ <;> omega
  · simp only [tempStep, Option.bind_some, ite_true, Option.some.injEq] at hs
    subst hs
    obtain ⟨h1, h2⟩ := (rawCount_incRefN hr 1).2 m m' hm hm'
    rw [tempEntry_inc, ledgerAt_replicate]
    have hk : incSkipped rc 1 = m + 1 - m' := by simp [incSkipped, hm, hm']
    rw [hk]
    simp only [InFlight.target, InFlight.weight, ite_true]
    omega

/-! ## Lists of skips on one object -/

section Skips

variable {a : Nat} {E : List InFlight}

theorem count_skipsOn_other (hE : ∀ y ∈ E, y = .skippedInc a ∨ y = .skippedDrop a) {y : InFlight}
    (h1 : y ≠ .skippedInc a) (h2 : y ≠ .skippedDrop a) : E.count y = 0 :=
  List.count_eq_zero_of_not_mem fun hm => by rcases hE y hm with e | e <;> contradiction

theorem ledgerAt_skipsOn (hE : ∀ y ∈ E, y = .skippedInc a ∨ y = .skippedDrop a) (c : Nat) :
    ledgerAt E c = if c = a then (E.count (.skippedDrop a) : Int) - E.count (.skippedInc a) else 0 := by
  induction E with
  | nil => simp [ledgerAt_nil]
  | cons y E ih =>
    have ih := ih fun z hz => hE z (List.mem_cons_of_mem _ hz)
    rw [ledgerAt_cons, ih]
    rcases hE y (List.mem_cons_self ..) with rfl | rfl
    · by_cases hc : c = a
      · subst hc; simp [InFlight.target, InFlight.weight]; omega
      · simp [InFlight.target, hc, Ne.symm hc]
    · by_cases hc : c = a
      · subst hc; simp [InFlight.target, InFlight.weight]; omega
      · simp [InFlight.target, hc, Ne.symm hc]

theorem skipsOn_target (hE : ∀ y ∈ E, y = .skippedInc a ∨ y = .skippedDrop a) {y : InFlight}
    (hy : y ∈ E) : y.target = a ∧ y.src = none := by
  rcases hE y hy with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem skipsOn_replicate (i d : Nat) :
    ∀ y ∈ List.replicate i (InFlight.skippedInc a) ++ List.replicate d (InFlight.skippedDrop a),
      y = .skippedInc a ∨ y = .skippedDrop a := fun y hy => by
  rcases List.mem_append.mp hy with h | h
  · exact .inl (List.eq_of_mem_replicate h)
  · exact .inr (List.eq_of_mem_replicate h)

end Skips

/-- **Swapping one object's skips**: with `E` and `E'` skips on `a`, an
object outside the deletion worklist, and the threads' references to
`a` making up the difference in their net corrections, the counts
balance with the one exactly when with the other. -/
theorem GlobalCount.swapAt {H : LeanHeap} {held held' : Nat → Nat} {L E E' : List InFlight}
    {D : List Nat} {a : Nat} (ha : (H a).isSome) (hD : a ∉ D)
    (hE : ∀ y ∈ E, y = .skippedInc a ∨ y = .skippedDrop a)
    (hE' : ∀ y ∈ E', y = .skippedInc a ∨ y = .skippedDrop a)
    (hoff : ∀ c, c ≠ a → held c = held' c)
    (hbal : (held a : Int) + ledgerAt E a = held' a + ledgerAt E' a) :
    GlobalCount H held (L ++ E) D → GlobalCount H held' (L ++ E') D := by
  have hca : ∀ c, c ∈ D ∨ H c = none → c ≠ a := fun c hc e => by
    subst e
    rcases hc with hc | hc
    · exact hD hc
    · rw [hc] at ha; cases ha
  rintro ⟨S, hS, heq, hnd, hlive, hU, hst⟩
  refine ⟨S, hS, fun c o n hc hcD hr => ?_, hnd, hlive, fun c hc => ?_, fun src c => ?_⟩
  · have := heq c o n hc hcD hr
    rw [ledgerAt_append] at this ⊢
    by_cases e : c = a
    · subst e; omega
    · have h1 := ledgerAt_skipsOn hE c
      have h2 := ledgerAt_skipsOn hE' c
      rw [ite_eq_right_of_eq_false _ _ (eq_false e)] at h1 h2
      rw [← hoff c e]; omega
  · have hc' := hca c hc
    obtain ⟨h0, hsrc, hedge⟩ := hU c hc
    refine ⟨by rw [← hoff c hc']; exact h0, fun x hx ht => ?_, fun c' oc hc'' => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hsrc x (List.mem_append_left _ hx) ht
      · exact absurd ((skipsOn_target hE' hx).1.symm.trans ht).symm hc'
    · rw [hedge c' oc hc'', List.count_append, List.count_append,
        count_skipsOn_other hE (by simp) (by simp), count_skipsOn_other hE' (by simp) (by simp)]
  · have := hst src c
    rw [List.count_append, count_skipsOn_other hE (by simp) (by simp)] at this
    rw [List.count_append, count_skipsOn_other hE' (by simp) (by simp)]
    exact this

/-- The headroom bound carries over to a ledger with the same pending
increments and drops whose undercounted objects are among the first's,
or below `LEAN_RC_STICKY`. -/
theorem Headroom.of_undercounts {H : LeanHeap} {L L' : List InFlight} {D : List Nat} {S : Nat → Nat}
    (hi : ∀ c, L'.count (.incPending c) = L.count (.incPending c))
    (hd : ∀ c, L'.count (.decPending c) = L.count (.decPending c))
    (hu : ∀ c o, H c = some o → Undercounts L' c → o.1.rc ≤ Layout.rcSticky ∨ Undercounts L c)
    (h : Headroom H L D S) : Headroom H L' D S := by
  intro c o hc hcD h0 h1
  obtain ⟨k1, k2⟩ := h c o hc hcD h0 h1
  rw [hi, hd]
  refine ⟨k1, fun hs => k2 ?_⟩
  rcases hs with hs | hs
  · exact .inl hs
  · exact hu c o hc hs

/-- No drop exhausts an object at an untracked count. -/
theorem not_dropExhausts_of_untracked {H : LeanHeap} {a b : Nat} {o : Obj} (ho : H a = some o)
    (h : (rcKind o.1.rc).logical = none) : ¬ DropExhausts H b a := fun hx => by
  cases hx with
  | mk R hc hl _ _ _ => rw [ho] at hc; cases hc; rw [h] at hl; cases hl

/-! ## The projection at any count -/

/-- **The projection of one state at any count.** The ledger is `L₀ ++ T`
up to order, `T` skips on `a` (the call's temporaries' entries: `i`
`skippedInc`, `d` `skippedDrop`). The projection erases `j` completed
pairs (a `skippedInc` with a `skippedDrop`), and `m` of the call's held
references to `a` together with `m` more `skippedInc` entries; the
residue `R`, the rest of `T`, stays. That is an algebraic cancellation:
references are interchangeable, and the ledger does not say which
temporary an entry is from. The heap is unchanged.
- The invariant holds in one exactly when in the other, and so do the
  discipline's partition of the references, `StaleOnly` of every object
  but `a`, and what the other threads reach (`Accessible`).
- The headroom bound, every drop's ledger condition and the discipline's
  `skipped` clause carry from the state to its projection (the
  projection's entries are among the state's).
- Back, the bound and the `skipped` clause when the count of `a` is at
  most `LEAN_RC_STICKY`, or `T` has no `skippedInc`, or the residue keeps
  one (otherwise erasing a pair can drop the last entry that made the
  bound consult `a`'s pending drops: above `LEAN_RC_STICKY` the bound
  binds them only while an undercounting entry stands, a `skippedInc`
  or a negative `reset`, so erasing the last `skippedInc` removes the
  bound only when no other such entry keeps it); and a drop's ledger
  condition when the drop cannot exhaust `a` (`not_dropExhausts_of_untracked`). -/
theorem RunState.tempLiveProject {a : Nat} (s : RunState) {L₀ T : List InFlight}
    (hT : ∀ y ∈ T, y = .skippedInc a ∨ y = .skippedDrop a) (hL : s.g.L.Perm (L₀ ++ T))
    {o : Obj} (ho : s.g.V.heap a = some o) (hD : a ∉ s.g.D) {m j : Nat}
    (hj : j ≤ T.count (.skippedDrop a)) (hmj : m + j ≤ T.count (.skippedInc a))
    (hm : m ≤ s.mine a) (hmine : s.mine a ≤ s.g.held a) :
    let R := List.replicate (T.count (.skippedInc a) - m - j) (InFlight.skippedInc a) ++
      List.replicate (T.count (.skippedDrop a) - j) (InFlight.skippedDrop a)
    let e := fun c => if c = a then m else 0
    let s' : RunState := ⟨{ s.g with held := fun c => s.g.held c - e c, L := L₀ ++ R },
      fun c => s.mine c - e c, s.mineTok, s.hfTok, s.callWin⟩
    (s.g.Inv ↔ s'.g.Inv) ∧
    (∀ x q, x + s.mine q ≤ s.g.held q ↔ x + s'.mine q ≤ s'.g.held q) ∧
    (∀ c, c ≠ a → (StaleOnly s.g.L c ↔ StaleOnly s'.g.L c)) ∧
    (∀ hf x, Accessible hf s x ↔ Accessible hf s' x) ∧
    (∀ S, Headroom s.g.V.heap s.g.L s.g.D S → Headroom s'.g.V.heap s'.g.L s'.g.D S) ∧
    (∀ b, DropLedgerOK s.g.L s.g.V.heap b → DropLedgerOK s'.g.L s'.g.V.heap b) ∧
    (∀ c oc, s.g.V.heap c = some oc →
      (0 < s.g.L.count (.skippedInc c) → oc.1.rc ≤ Layout.rcStickyDrop) →
      (0 < s'.g.L.count (.skippedInc c) → oc.1.rc ≤ Layout.rcStickyDrop)) ∧
    ((o.1.rc ≤ Layout.rcSticky ∨ T.count (.skippedInc a) = 0 ∨ m + j < T.count (.skippedInc a)) →
      (∀ S, Headroom s'.g.V.heap s'.g.L s'.g.D S → Headroom s.g.V.heap s.g.L s.g.D S) ∧
      ∀ c oc, s.g.V.heap c = some oc →
        (0 < s'.g.L.count (.skippedInc c) → oc.1.rc ≤ Layout.rcStickyDrop) →
        (0 < s.g.L.count (.skippedInc c) → oc.1.rc ≤ Layout.rcStickyDrop)) ∧
    (∀ b, ¬ DropExhausts s.g.V.heap b a →
      DropLedgerOK s'.g.L s'.g.V.heap b → DropLedgerOK s.g.L s.g.V.heap b) := by
  intro R e s'
  have hR : ∀ y ∈ R, y = .skippedInc a ∨ y = .skippedDrop a := skipsOn_replicate _ _
  have hRi : R.count (.skippedInc a) = T.count (.skippedInc a) - m - j := by
    simp [R, List.count_replicate]
  have hRd : R.count (.skippedDrop a) = T.count (.skippedDrop a) - j := by
    simp [R, List.count_replicate]
  have hcL : ∀ y, s.g.L.count y = L₀.count y + T.count y := fun y => by
    rw [hL.count_eq, List.count_append]
  have hcR : ∀ y, (L₀ ++ R).count y = L₀.count y + R.count y := fun y => List.count_append ..
  have hother : ∀ y, y ≠ .skippedInc a → y ≠ .skippedDrop a → (L₀ ++ R).count y = s.g.L.count y :=
    fun y h1 h2 => by rw [hcR, hcL, count_skipsOn_other hR h1 h2, count_skipsOn_other hT h1 h2]
  have hle : ∀ y, (L₀ ++ R).count y ≤ s.g.L.count y := fun y => by
    by_cases h1 : y = .skippedInc a
    · subst h1; rw [hcR, hcL, hRi]; omega
    · by_cases h2 : y = .skippedDrop a
      · subst h2; rw [hcR, hcL, hRd]; omega
      · exact Nat.le_of_eq (hother y h1 h2)
  have hmem : ∀ y ∈ L₀ ++ R, y ∈ s.g.L := fun y hy =>
    List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hy) (hle y))
  have hsI : ∀ c, c ≠ a → (L₀ ++ R).count (.skippedInc c) = s.g.L.count (.skippedInc c) :=
    fun c hc => hother _ (by simp [hc]) (by simp)
  have hst : ∀ y z, s.g.L.count (.stale y z) = (L₀ ++ R).count (.stale y z) := fun y z =>
    (hother _ (by simp) (by simp)).symm
  have hsplit : ∀ x q, x + s.mine q ≤ s.g.held q ↔ x + s'.mine q ≤ s'.g.held q := fun x q => by
    show _ ↔ x + (s.mine q - e q) ≤ s.g.held q - e q
    by_cases h : q = a
    · subst h; simp only [e, ite_true]; omega
    · simp [e, h]
  refine ⟨?_, hsplit, fun c hc => ?_, fun hf x => ?_, fun _ h => ?_, fun b h y hy => h y (hmem y hy),
    fun c oc _ h hp => h (Nat.lt_of_lt_of_le hp (hle _)), fun hU => ⟨fun _ h => ?_, fun c oc hc h hp => ?_⟩,
    fun b hne h y hy c hc => ?_⟩
  · -- the invariant
    show GlobalInv _ _ _ _ ↔ GlobalInv _ _ _ _
    have hp : GlobalInv s.g.V s.g.held s.g.L s.g.D ↔ GlobalInv s.g.V s.g.held (L₀ ++ T) s.g.D :=
      ⟨fun h => ⟨h.1.perm hL, h.2⟩, fun h => ⟨h.1.perm hL.symm, h.2⟩⟩
    rw [hp]
    have hha : (s.g.V.heap a).isSome := by rw [ho]; rfl
    have hoff : ∀ c, c ≠ a → s.g.held c = s.g.held c - e c := fun c hc => by simp [e, hc]
    have hbal : (s.g.held a : Int) + ledgerAt T a = ((s.g.held a - e a : Nat) : Int) + ledgerAt R a := by
      rw [ledgerAt_skipsOn hT, ledgerAt_skipsOn hR]
      simp only [e, ite_true, hRi, hRd]; omega
    exact ⟨fun h => ⟨GlobalCount.swapAt hha hD hT hR hoff hbal h.1, h.2⟩,
      fun h => ⟨GlobalCount.swapAt hha hD hR hT (fun c hc => (hoff c hc).symm) hbal.symm h.1, h.2⟩⟩
  · -- `StaleOnly` of another object
    constructor
    · exact fun h y hy => h y (hmem y hy)
    · intro h y hy ht
      rcases List.mem_append.mp (hL.mem_iff.mp hy) with hy | hy
      · exact h y (List.mem_append_left _ hy) ht
      · exact absurd ((skipsOn_target hT hy).1.symm.trans ht).symm hc
  · -- what the other threads reach
    have hroots : ∀ r, (s.mine r + hf r < s.g.held r ∨
        (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) ↔
        (s'.mine r + hf r < s'.g.held r ∨
        (∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s'.g.D) := fun r => by
      refine or_congr ?_ Iff.rfl
      have := hsplit (hf r + 1) r
      constructor <;> intro h <;> omega
    exact ⟨fun h => h.congr_stale hst fun r hr => (hroots r).mp hr,
      fun h => h.congr_stale (fun y z => (hst y z).symm) fun r hr => (hroots r).mpr hr⟩
  · -- the headroom bound, forward
    exact Headroom.of_undercounts (fun c => hother _ (by simp) (by simp))
      (fun c => hother _ (by simp) (by simp)) (fun c _ _ hu => .inr (hu.mono hmem)) h
  · -- the headroom bound, back
    refine Headroom.of_undercounts (fun c => (hother _ (by simp) (by simp)).symm)
      (fun c => (hother _ (by simp) (by simp)).symm)
      (fun c oc hc hu => ?_) h
    rcases hu with hu | ⟨d, hd, hu⟩
    · by_cases hca : c = a
      · subst hca; rw [ho] at hc; cases hc
        rcases hU with hU | hU | hU
        · exact .inl hU
        · refine .inr (.inl (List.count_pos_iff.mp ?_))
          have := List.count_pos_iff.mpr hu
          rw [hcL, hU] at this; rw [hcR]; omega
        · refine .inr (.inl (List.count_pos_iff.mp ?_))
          rw [hcR, hRi]; omega
      · exact .inr (.inl (List.count_pos_iff.mp (by
          rw [hsI c hca]; exact List.count_pos_iff.mpr hu)))
    · exact .inr (.inr ⟨d, hd, List.count_pos_iff.mp (by
        rw [hother _ (by simp) (by simp)]; exact List.count_pos_iff.mpr hu)⟩)
  · -- the `skipped` clause, back
    by_cases hca : c = a
    · subst hca; rw [ho] at hc; cases hc
      rcases hU with hU | hU | hU
      · have : Layout.rcSticky ≤ Layout.rcStickyDrop := by decide
        omega
      · apply h; rw [hcL, hU] at hp; show 0 < (L₀ ++ R).count _; rw [hcR]; omega
      · apply h; show 0 < (L₀ ++ R).count _; rw [hcR, hRi]; omega
    · exact h (by show 0 < (L₀ ++ R).count _; rw [hsI c hca]; exact hp)
  · -- a drop's ledger condition, back
    rcases List.mem_append.mp (hL.mem_iff.mp hy) with hy | hy
    · exact h y (List.mem_append_left _ hy) c hc
    · obtain ⟨ht, hs⟩ := skipsOn_target hT hy
      exact ⟨fun e' => absurd (ht ▸ e' ▸ hc) hne, by rw [hs]; simp⟩

/-! ## Every state of the window -/

/-- **Every state of the window meets the projection's premises**: the
ledger is `L₀ ++ T` with `T` the temporaries' skips, `a` an object off
the deletion list, and the open temporaries the call holds (those not
stored) among its references, so `RunState.tempLiveProject` applies with
any `m` of them and `j` pairs (`m + j` at most the `skippedInc`, `j` at
most the `skippedDrop` entries of `T`). The projection also needs the
call's references among the threads' (`mine a ≤ held a`), which the
window does not constrain: the ownership partition gives it
(`Discipline.held_ge`, as in `TempRun.boundary`), and
`BigTempLive.boundary` takes it as a premise. -/
theorem BigTempLive.project {a : Nat} {win : List (RunState × List (Bool × Int))}
    {stored : RunState × List (Bool × Int) → List Nat} (hq : BigTempLive a win stored)
    {p : RunState × List (Bool × Int)} (hp : p ∈ win) :
    ∃ L₀ o, p.1.g.L.Perm (L₀ ++ tempLogSkips a p.2) ∧
      (∀ x, x ∉ tempLogSkips a p.2 → L₀.count x = p.1.g.L.count x) ∧
      p.1.g.V.heap a = some o ∧ a ∉ p.1.g.D ∧ 0 ≤ tempExcess (p.2.map Prod.fst) ∧
      (tempExcess (p.2.map Prod.fst)).toNat - ownedEdgesFrom p.1.g.V.heap p.1.g.L (stored p) a ≤
        p.1.mine a := by
  obtain ⟨ha, hD, hw, ⟨-, -, -, hk2⟩, ⟨L₀, hL⟩⟩ := hq p hp
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
  refine ⟨L₀, o, hL, fun x hx => ?_, ho, hD, hw.excess_nonneg, by omega⟩
  rw [hL.count_eq, List.count_append, List.count_eq_zero_of_not_mem hx, Nat.add_zero]

/-- **At the call's boundary the temporaries leave a signed residue.**
The state's ledger is `L₀ ++ T`, and `T`'s completed pairs erased leave
`R`: the `skippedInc` entries beyond the `skippedDrop` ones, or the
`skippedDrop` entries beyond the `skippedInc` ones (the sign is not fixed
here: it needs the counts' history, which the window does not record;
`BigTempSign.lean` fixes it under the history premise `SkipsOrdered`). Nothing held is
erased, so this holds at every state of the window; at the call's
boundary, every temporary closed (`tempExcess = 0`: as many drops as
increments), it erases all that cancels. The invariant
holds with `T` exactly when with `R`, the
headroom bound and every drop's ledger condition carry over, and `R`'s
net correction is the surplus `d - i`. A drop that skipped after its
increment wrote (a live count carried into the sticky-drop band between
them) is a `skippedDrop` no `skippedInc` matches: the count keeps the
increment, and `R` accounts for it; where `a`'s count is a raw one
(`rawCount` is `some`: a single-threaded count, or a multi-threaded one
above `LEAN_RC_STUCK_ST`, the sticky-drop and frozen bands included), the
invariant reads `a`'s ledger balance, and erasing a nonzero `R` too
breaks it (`tests/LeanObjectModelTests/BigTemp.lean`); at a persistent or
stuck count it reads none, and `R` is not needed. At a count frozen
through the call, and at one live through it, `R` is empty. -/
theorem BigTempLive.boundary {a : Nat} {win : List (RunState × List (Bool × Int))}
    {stored : RunState × List (Bool × Int) → List Nat} (hq : BigTempLive a win stored)
    {p : RunState × List (Bool × Int)} (hp : p ∈ win) (hmine : p.1.mine a ≤ p.1.g.held a) :
    ∃ L₀, p.1.g.L.Perm (L₀ ++ tempLogSkips a p.2) ∧
      let i := (tempLogSkips a p.2).count (.skippedInc a)
      let d := (tempLogSkips a p.2).count (.skippedDrop a)
      let R := List.replicate (i - min i d) (InFlight.skippedInc a) ++
        List.replicate (d - min i d) (InFlight.skippedDrop a)
      (p.1.g.Inv ↔ GlobalInv p.1.g.V p.1.g.held (L₀ ++ R) p.1.g.D) ∧
      (∀ S, Headroom p.1.g.V.heap p.1.g.L p.1.g.D S → Headroom p.1.g.V.heap (L₀ ++ R) p.1.g.D S) ∧
      (∀ b, DropLedgerOK p.1.g.L p.1.g.V.heap b → DropLedgerOK (L₀ ++ R) p.1.g.V.heap b) ∧
      ledgerAt R a = (d : Int) - i ∧ (i = 0 ∨ d = 0 → R = tempLogSkips a p.2 ∨ R.Perm (tempLogSkips a p.2)) := by
  obtain ⟨L₀, o, hL, -, ho, hD, -, -⟩ := hq.project hp
  refine ⟨L₀, hL, ?_⟩
  intro i d R
  have hT := fun y (hy : y ∈ tempLogSkips a p.2) => mem_tempLogSkips hy
  obtain ⟨hI, -, -, -, hH, hX, -, -, -⟩ := RunState.tempLiveProject p.1 hT hL ho hD
    (m := 0) (j := min i d) (Nat.min_le_right _ _) (by omega) (Nat.zero_le _) hmine
  have hs : ∀ c, p.1.g.held c - (if c = a then 0 else 0) = p.1.g.held c := fun c => by
    split <;> rfl
  have e : (fun c => p.1.g.held c - (if c = a then 0 else 0)) = p.1.g.held := funext hs
  simp only [Nat.sub_zero] at hI hH hX
  refine ⟨?_, ?_, ?_, ?_, fun hz => .inr ?_⟩
  · refine hI.trans ?_
    show GlobalInv _ _ _ _ ↔ GlobalInv _ _ _ _
    rw [e]
  · exact hH
  · exact hX
  · rw [ledgerAt_skipsOn (skipsOn_replicate _ _), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    simp only [List.count_append, List.count_replicate_self, List.count_replicate]
    simp; omega
  · refine List.perm_iff_count.mpr fun y => ?_
    by_cases h1 : y = .skippedInc a
    · subst h1; simp [R, List.count_replicate]; omega
    · by_cases h2 : y = .skippedDrop a
      · subst h2; simp [R, List.count_replicate]; omega
      · rw [count_skipsOn_other (skipsOn_replicate _ _) h1 h2, count_skipsOn_other hT h1 h2]

/-- **A frozen window is a window at any count**: `BigTempQuiet` gives
`BigTempLive` with a skip-equivalent log, each temporary step logged at
the state's own count, which is frozen (`tempLogSkips_frozen`): the
entries are the same at every frozen count, so this is not a history of
the counts the checks read. -/
theorem BigTempQuiet.toLive {a : Nat} {win : List (RunState × List Bool)}
    {stored : RunState × List Bool → List Nat} (hq : BigTempQuiet a win stored) :
    BigTempLive a (win.map fun p => (p.1, p.2.map fun b => (b, ((p.1.g.V.heap a).map (·.1.rc)).getD 0)))
      (fun p => stored (p.1, p.2.map Prod.fst)) := by
  intro p' hp'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨⟨o, ho, hf⟩, hD, hw, hpriv, ⟨L₀, hL⟩⟩ := hq p hp
  have hmap : (p.2.map fun b => (b, ((p.1.g.V.heap a).map (·.1.rc)).getD 0)).map Prod.fst = p.2 := by
    simp [Function.comp_def]
  simp only [hmap]
  refine ⟨by rw [ho]; rfl, hD, hw, hpriv, L₀, ?_⟩
  rw [tempLogSkips_frozen a (fun e he => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp he
    simp only [ho, Option.map_some, Option.getD_some]; exact hf), hmap]
  exact hL

/-! ## The window from a labelled run -/

theorem tempExcess_append (l l' : List Bool) : tempExcess (l ++ l') = tempExcess l + tempExcess l' := by
  simp only [tempExcess, List.count_append]; push_cast; omega

theorem TempWord.of_append {l l' : List Bool} (h : TempWord (l ++ l')) : TempWord l := fun k => by
  by_cases hk : k ≤ l.length
  · have := h k; rwa [List.take_append_of_le_length hk] at this
  · have := h l.length
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at this
    rw [List.take_of_length_le (by omega)]; exact this

/-- A step's ledger keeps every entry that discounts no edge. -/
theorem LedgerStep.count_le {R : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (h : LedgerStep R L L' H') {y : InFlight} (hy : y.src = none) : L.count y ≤ L'.count y := by
  rcases h with ⟨L₂, rfl, -⟩ | ⟨q, rfl, -⟩
  · rw [List.count_append]; omega
  · rw [List.count_filter (by simp [hy])]; exact Nat.le_refl _

/-- The call's own step keeps every ledger entry that discounts no edge. -/
theorem OwnStep.count_le {A : AddrProfile} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') (hinv : s.g.Inv) {y : InFlight} (hy : y.src = none) :
    s.g.L.count y ≤ s'.g.L.count y := by
  rcases h.facts_or hinv with hF | hw
  · exact (hF.ledger fun _ => False).count_le hy
  · obtain ⟨N, hW⟩ := hw.step.writes
    exact hW.ledger.1.count_le hy

theorem OtherStep.count_le {A : AddrProfile} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) {y : InFlight} (hy : y.src = none)
    (he : ∀ r a, y ≠ .edgeInc r a) (hi : ∀ a, y ≠ .incPending a) :
    s.g.L.count y ≤ s'.g.L.count y := by
  obtain ⟨R, -, ⟨L₁, hL, hc₁, hsk⟩ | ⟨_, _, _, -, -, -, -, -, -, -, hc⟩ | ⟨-, hpl, -⟩, -⟩ :=
    h.step.ledger hd.deletions
  · by_cases hk : ∃ b, y = .skippedInc b
    · obtain ⟨b, rfl⟩ := hk; exact hsk b
    · rw [hc₁ y fun b e => hk ⟨b, e⟩]
      rcases hL with hL | ⟨L₂, y', z, -, hL', -⟩
      · exact hL.count_le hy
      · rw [hL', List.count_append, List.count_append]; omega
  · exact Nat.le_of_eq (hc y fun z e => by subst e; cases hy).symm
  · exact hpl.count_le he hi

theorem exists_perm_append_of_count_le {L T : List InFlight} (h : ∀ y, T.count y ≤ L.count y) :
    ∃ L₀, L.Perm (L₀ ++ T) := by
  induction T generalizing L with
  | nil => exact ⟨L, by simp⟩
  | cons x T ih =>
    have hx : x ∈ L := List.count_pos_iff.mp (by have := h x; simp at this; omega)
    obtain ⟨L₀, hL₀⟩ := ih (L := L.erase x) fun y => by
      have := h y
      rw [List.count_erase]
      by_cases e : x = y
      · subst e; simp at this ⊢; omega
      · simp only [List.count_cons] at this
        simp [e]; split at this <;> simp_all
    exact ⟨L₀, (List.perm_cons_erase hx).trans ((hL₀.cons x).trans List.perm_middle.symm)⟩

theorem decLog_fst (rc : Int) (k : Nat) :
    (decLog rc k).map Prod.fst = List.replicate k false := by
  simp [decLog, Function.comp_def, List.map_const']

theorem tempExcess_decLog (rc : Int) (k : Nat) :
    tempExcess ((decLog rc k).map Prod.fst) = -(k : Int) := by
  rw [decLog_fst]; simp [tempExcess, List.count_replicate]

/-- The slots counted from objects whose heap entries are unchanged. -/
theorem edgesFrom_of_eq {H H' : LeanHeap} {S : List Nat} (h : ∀ b ∈ S, H' b = H b) (a : Nat) :
    edgesFrom H' S a = edgesFrom H S a :=
  edgesFrom_congr (fun b hb => by rw [h b hb]) a

/-- The slots from a list, one member split off. -/
theorem edgesFrom_erase {H : LeanHeap} {S : List Nat} {q : Nat} (hq : q ∈ S) {o : Obj}
    (ho : H q = some o) (a : Nat) :
    edgesFrom H S a = o.2.refs.count a + edgesFrom H (S.erase q) a := by
  rw [edgesFrom_perm (List.perm_cons_erase hq) a, edgesFrom_cons, ho]; rfl

/-- Owning slots from objects with no `stale` entry are their slots. -/
theorem ownedEdgesFrom_eq {H : LeanHeap} {L : List InFlight} {S : List Nat} {a : Nat}
    (h : ∀ b ∈ S, L.count (.stale b a) = 0) : ownedEdgesFrom H L S a = edgesFrom H S a := by
  unfold ownedEdgesFrom edgesFrom
  congr 1
  exact List.map_congr_left fun b hb => by rw [h b hb, Nat.sub_zero]

/-- A step's entries keep the temporaries' skips. -/
theorem tempLogSkips_count_le {L L' : List InFlight} {log : List (Bool × Int)} {a : Nat}
    (hT : ∀ y, (tempLogSkips a log).count y ≤ L.count y)
    (hk : ∀ y, y.src = none → (∀ r b, y ≠ .edgeInc r b) → (∀ b, y ≠ .incPending b) →
      L.count y ≤ L'.count y) (y : InFlight) :
    (tempLogSkips a log).count y ≤ L'.count y := by
  by_cases hy : y = .skippedInc a ∨ y = .skippedDrop a
  · have : y.src = none := by rcases hy with rfl | rfl <;> rfl
    exact Nat.le_trans (hT y) (hk y this (by rcases hy with rfl | rfl <;> nofun)
      (by rcases hy with rfl | rfl <;> nofun))
  · rw [count_skipsOn_other (fun z hz => mem_tempLogSkips hz) (fun e => hy (.inl e))
      (fun e => hy (.inr e))]
    exact Nat.zero_le _

/-- **Along a labelled run, from a state of the ownership discipline**:
the discipline holds, the temporaries' skips are entries of the ledger
(every step keeps the skips: `LedgerStep.count_le`,
`OtherStep.count_le`), the call holds its open temporaries held directly
beside the references it held at the start, the open temporaries are
those held directly and the holders' slots to `a` (relative to the
start's), and the holders stay the call's (`Holder`: no other thread
reaches them, `OtherStep.keepHolder`; the call's own steps leave them as
they are, `OwnStep.keepHolder`). -/
theorem TempRun.inv {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {a : Nat} {s₀ s : RunState}
    {S₀ S : List Nat} {n₀ n : Nat} {log : List (Bool × Int)}
    (h : TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s) (hd : Discipline Q hf s₀)
    (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) :
    Discipline Q hf s ∧ (∀ y, (tempLogSkips a log).count y ≤ s.g.L.count y) ∧
      s₀.mine a + n ≤ s.mine a + n₀ ∧
      tempExcess (log.map Prod.fst) + n₀ + edgesFrom s₀.g.V.heap S₀ a =
        n + edgesFrom s.g.V.heap S a ∧
      S.Nodup ∧ ∀ q ∈ S, Holder s q ∧ q ≠ a := by
  induction h with
  | done => exact ⟨hd, by simp [tempLogSkips], by omega, by simp [tempExcess], hS₀⟩
  | @inc log S n s s' c p o _ hs hc hp _ hH hL ih =>
    obtain ⟨hd', hT, hm, hE, hN, hS⟩ := ih
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q hq => by
      rw [hH]; simp [LeanHeap.setRc, (hS q hq).2]
    refine ⟨(hs.discipline hd').2.1, fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · rw [tempLogSkips_append, tempLogSkips_singleton, hL, List.count_append, List.count_append]
      have := hT y; omega
    · rw [hs.mine_eq]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess] at hE ⊢; omega
    · exact hs.keepHolder hd' (hS q hq).1 (hc q) (by rw [hp, single_ne (hS q hq).2]) (hkeep q hq)
  | @dec log S n s s' c p o _ hs hc hp _ hH hL ih =>
    obtain ⟨hd', hT, hm, hE, hN, hS⟩ := ih
    have h1 := hs.consumed a
    rw [hc, single_self] at h1
    obtain ⟨rc', -, hH⟩ := hH
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q hq => by
      rw [hH]; simp [LeanHeap.setRc, (hS q hq).2]
    refine ⟨(hs.discipline hd').2.1, fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · rw [tempLogSkips_append, tempLogSkips_singleton, hL, List.count_append, List.count_append]
      have := hT y; omega
    · rw [hs.mine_eq]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess] at hE ⊢; omega
    · exact hs.keepHolder hd' (hS q hq).1 (by rw [hc, single_ne (hS q hq).2]) (hp q) (hkeep q hq)
  | @own log S n s s' c p _ hs hca hfr ih =>
    obtain ⟨hd', hT, hm, hE, hN, hS⟩ := ih
    refine ⟨(hs.discipline hd').2.1,
      tempLogSkips_count_le hT fun y hy _ _ => hs.count_le hd'.inv hy, ?_, ?_, hN,
      fun q hq => ⟨hs.keepHolder hd' (hS q hq).1 (hfr q hq).1 (hfr q hq).2.1 (hfr q hq).2.2,
        (hS q hq).2⟩⟩
    · rw [hs.mine_eq]; simp only [hca]; omega
    · rw [edgesFrom_of_eq fun q hq => (hfr q hq).2.2]; exact hE
  | @env log S n s s' c p _ hs ih =>
    obtain ⟨hd', hT, hm, hE, hN, hS⟩ := ih
    have hk := fun q hq => hs.keepHolder hd' (hS q hq).1
    refine ⟨(hs.discipline hd').2.1, tempLogSkips_count_le hT fun y hy he hi => hs.count_le hd' hy he hi,
      by rw [hs.mine_eq]; exact hm, ?_, hN, fun q hq => ⟨(hk q hq).1, (hS q hq).2⟩⟩
    rw [edgesFrom_of_eq fun q hq => (hk q hq).2]; exact hE
  | @store log S n k q s s' c p o' _ hs _ hqa hq0 hq1 hrc hc hp hk _ hoff _ hfr ih =>
    obtain ⟨hd', hT, hm, hE, hN, hS⟩ := ih
    have h1 := hs.consumed a
    rw [hc, hk] at h1
    have hqS : q ∉ S := fun hq => by
      have := (hS q hq).1.isSome; rw [hq0] at this; cases this
    have hne : ∀ q' ∈ S, q' ≠ q := fun q' hq' e => hqS (e ▸ hq')
    refine ⟨(hs.discipline hd').2.1,
      tempLogSkips_count_le hT fun y hy _ _ => hs.count_le hd'.inv hy, ?_, ?_,
      List.nodup_cons.mpr ⟨hqS, hN⟩, fun q' hq' => ?_⟩
    · rw [hs.mine_eq]; simp only [hc, hp, hk, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_cons, hq1, edgesFrom_of_eq fun q' hq' => hoff q' (hne q' hq')]
      simp only [Option.map_some, Option.getD_some, hk]
      push_cast at hE ⊢; omega
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ⟨hs.newHolder hd' hq0 hq1 hrc (by rw [hp, single_self]), hqa⟩
      · exact ⟨hs.keepHolder hd' (hS q' hq').1 (hfr q' hq') (by rw [hp, single_ne (hne q' hq')])
          (hoff q' (hne q' hq')), (hS q' hq').2⟩
  | @retire log S n q s s' c p o _ hs hqS hc ho hq0 hp hfr ih =>
    obtain ⟨hd', hT, hm, hE, hN, hS⟩ := ih
    have hqa := (hS q hqS).2
    have hmem : ∀ q', q' ∈ S.erase q → q' ∈ S ∧ q' ≠ q := fun q' h' =>
      ((List.Nodup.mem_erase_iff hN).mp h').symm
    have hkeep : ∀ q' ∈ S.erase q, s'.g.V.heap q' = s.g.V.heap q' := fun q' h' =>
      hfr q' (hmem q' h').1 (hmem q' h').2
    refine ⟨(hs.discipline hd').2.1,
      tempLogSkips_count_le hT fun y hy _ _ => hs.count_le hd'.inv hy, ?_, ?_,
      hN.erase q, fun q' h' => ?_⟩
    · rw [hs.mine_eq]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_of_eq hkeep]
      rw [edgesFrom_erase hqS ho] at hE
      push_cast at hE ⊢; omega
    · obtain ⟨h1, h2⟩ := hmem q' h'
      refine ⟨hs.keepHolder hd' (hS q' h1).1 (by rw [hc, single_ne h2]) ?_ (hkeep q' h'),
        (hS q' h1).2⟩
      rw [hp]; exact (hS q' h1).1.refs_zero ho (hS q hqS).1.2
  | @dropStored log S n q s s' c p o oa _ hs hqS hc hp ho hq0 _ hfr _ _ hL ih =>
    obtain ⟨hd', hT, hm, hE, hN, hS⟩ := ih
    have hqa := (hS q hqS).2
    have hmem : ∀ q', q' ∈ S.erase q → q' ∈ S ∧ q' ≠ q := fun q' h' =>
      ((List.Nodup.mem_erase_iff hN).mp h').symm
    have hkeep : ∀ q' ∈ S.erase q, s'.g.V.heap q' = s.g.V.heap q' := fun q' h' =>
      hfr q' (hmem q' h').1 (hmem q' h').2
    obtain ⟨L₂, hL, hL₂⟩ := hL
    refine ⟨(hs.discipline hd').2.1, fun y => ?_, ?_, ?_, hN.erase q, fun q' h' => ?_⟩
    · rw [tempLogSkips_append, hL, List.count_append, List.count_append]
      have := hT y; have := hL₂ y; omega
    · rw [hs.mine_eq]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append, tempExcess_decLog]
      rw [edgesFrom_erase hqS ho] at hE
      push_cast at hE ⊢; omega
    · obtain ⟨h1, h2⟩ := hmem q' h'
      exact ⟨hs.keepHolder hd' (hS q' h1).1 (by rw [hc, single_ne h2]) (hp q') (hkeep q' h'),
        (hS q' h1).2⟩

/-- **The window assumption, derived from a labelled run** in the
whole-primitive model: from a state of the ownership discipline, for an
argument `a` the caller protects, a window of states each reached by a
labelled run from no holder and no open temporary, its log a `TempWord`
(the audited premise), is in `BigTempLive`, each state's stored
temporaries in its run's holders. The attribution, which `BigTempLive`
assumes of the ledger, comes from the labels. -/
theorem TempRun.bigTempLive {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {a : Nat}
    {s₀ : RunState} {win : List (RunState × List (Bool × Int))}
    {S : RunState × List (Bool × Int) → List Nat}
    (hrun : ∀ p ∈ win, ∃ n, TempRun A Ψ Q hf a s₀ [] 0 p.2 (S p) n p.1) (hd : Discipline Q hf s₀)
    (hQ : Q a) (hw : ∀ p ∈ win, TempWord (p.2.map Prod.fst)) : BigTempLive a win S := by
  intro p hp
  obtain ⟨n, hr⟩ := hrun p hp
  obtain ⟨hd', hT, hm, hE, hN, hS⟩ := hr.inv hd ⟨List.nodup_nil, nofun⟩
  have hk := (hw p hp).excess_nonneg
  have hO : ownedEdgesFrom p.1.g.V.heap p.1.g.L (S p) a = edgesFrom p.1.g.V.heap (S p) a :=
    ownedEdgesFrom_eq fun b hb => (hS b hb).1.2 a
  simp only [edgesFrom, List.map_nil, List.sum_nil] at hE
  refine ⟨hd'.present a hQ, hd'.notDeleting a hQ, hw p hp,
    ⟨hN, fun q hq => (hS q hq).1.1, ?_, ?_⟩, exists_perm_append_of_count_le hT⟩
  · rw [hO]; unfold edgesFrom; omega
  · rw [hO]; unfold edgesFrom; omega

/-- **At the end of a labelled run**, any prefix of the call's (nothing
held is erased; at the call's boundary, its temporaries all closed,
`tempExcess = 0`, it erases all that cancels), the state's ledger is `L₀ ++ T` and the invariant holds with `T` exactly
when with its residue (`BigTempLive.boundary`). -/
theorem TempRun.boundary {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {a : Nat}
    {s₀ s : RunState} {S : List Nat} {n : Nat} {log : List (Bool × Int)}
    (h : TempRun A Ψ Q hf a s₀ [] 0 log S n s)
    (hd : Discipline Q hf s₀) (hQ : Q a) (hw : TempWord (log.map Prod.fst)) :
    ∃ L₀, s.g.L.Perm (L₀ ++ tempLogSkips a log) ∧
      let i := (tempLogSkips a log).count (.skippedInc a)
      let d := (tempLogSkips a log).count (.skippedDrop a)
      let R := List.replicate (i - min i d) (InFlight.skippedInc a) ++
        List.replicate (d - min i d) (InFlight.skippedDrop a)
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (L₀ ++ R) s.g.D) ∧
      (∀ S, Headroom s.g.V.heap s.g.L s.g.D S → Headroom s.g.V.heap (L₀ ++ R) s.g.D S) ∧
      (∀ b, DropLedgerOK s.g.L s.g.V.heap b → DropLedgerOK (L₀ ++ R) s.g.V.heap b) ∧
      ledgerAt R a = (d : Int) - i := by
  have hq := TempRun.bigTempLive (win := [(s, log)]) (S := fun _ => S) (by simpa using ⟨n, h⟩) hd hQ
    (by simpa using hw)
  obtain ⟨hd', -⟩ := h.inv hd ⟨List.nodup_nil, nofun⟩
  obtain ⟨L₀, hL, hI, hH, hX, hR, -⟩ := hq.boundary (p := (s, log)) (by simp) (by
    show s.mine a ≤ s.g.held a
    have := hd'.held_ge a; omega)
  exact ⟨L₀, hL, hI, hH, hX, hR⟩

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.count_le` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.count_le : type_of% @OtherStep.count_le := @OtherStep.count_le

end LeanObjectModel
