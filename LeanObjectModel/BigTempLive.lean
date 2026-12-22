/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigTemp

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
  `tempLogSkips a log`, those of a log of temporary steps, each with the
  count it found (trusted definitions, docs/TRUST.md);
- `BigTempLive a win stored`, the window assumption at any count
  (trusted): per state, the argument an object off the deletion list,
  the temporaries a `TempWord`, private as in `BigTempQuiet`, and the
  ledger, up to order, the other entries followed by the temporaries'
  `tempLogSkips`. That each logged count is the one the call's own check
  found is part of the assumption (the attribution: the predicate on
  states cannot check it), as in `BigTempQuiet`. Nothing is assumed of
  how the counts move between the steps.
-/

@[expose] public section

namespace LeanObjectModel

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
the count it found. -/
def tempLogSkips (a : Nat) (log : List (Bool × Int)) : List InFlight :=
  log.flatMap fun e => tempEntry a e.2 e.1

/-- **The window assumption for a big-number call at any count**
(trusted, docs/TRUST.md), over the states `win` of the call's run, each
with the temporary steps the call has made on `a` by then, each with the
count its check found (`p.2`: its temporary references alone, not a
reference it keeps or returns, which its contract records, `SharedBig`;
a `TempWord`, so never more drops than increments):
- `a` is an object outside the deletion worklist, at any count;
- the temporaries are private, as in `BigTempQuiet`: the ones open are
  among the call's own references (`mine`) or stored in objects the call
  holds exclusively (`stored p`, the owning edges to `a` from them at
  most the open temporaries);
- the ledger is, up to order, the other entries followed by the
  temporaries' (`tempLogSkips`).
That each logged count is the one the call's own check found, so that
these entries are the call's own steps' and not another thread's alike
ones, is part of the assumption: the predicate on states cannot check
it. Nothing is assumed of how other threads move the count between the
steps: a live count carried into the sticky-drop band between an
increment and its drop is in the window, the drop logged at the count it
found and its skip recorded. -/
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

/-- **A labelled run of a call among other threads, its temporary steps
on `a` named** (trusted, docs/TRUST.md): a run of the call's own steps
(`OwnStep`) and the other threads' (`OtherStep`), from `s₀`, in which
the steps that are the call's temporary references to `a` are labelled
and logged, each with the count it found:
- `inc`: the call's `lean_inc` of `a` (it consumes nothing and produces
  one reference to `a`), its ledger the one before followed by what the
  increment records at the count it found (`tempEntry`, `Prim.incRefN`'s
  with `n = 1`);
- `dec`: the call's `lean_dec` of `a` (it consumes one reference to `a`
  and produces nothing), its ledger followed by what the drop records
  (`tempEntry`, `Prim.decRefLive`'s);
- `own`: any other step of the call that consumes no reference to `a`
  (the contract's own steps: a big-number primitive borrows its
  arguments, and a shared result's `lean_inc` produces one);
- `env`: another thread's step.
The labels are the attribution `BigTempLive` assumes; here they are part
of the run, and `TempRun.bigTempLive` derives the window assumption from
them. That the runtime's run of a big-number call is such a run, its
temporaries the steps labelled, is the trusted part. -/
inductive TempRun (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (a : Nat) (s₀ : RunState) :
    List (Bool × Int) → RunState → Prop
  | done : TempRun A Q hf a s₀ [] s₀
  | inc {log : List (Bool × Int)} {s s' : RunState} {c p : Nat → Nat} {o : Obj} :
      TempRun A Q hf a s₀ log s → OwnStep A Q hf c p s s' → (∀ q, c q = 0) → (∀ q, p q = single a q) →
      s.g.V.heap a = some o → s'.g.L = s.g.L ++ tempEntry a o.1.rc true →
      TempRun A Q hf a s₀ (log ++ [(true, o.1.rc)]) s'
  | dec {log : List (Bool × Int)} {s s' : RunState} {c p : Nat → Nat} {o : Obj} :
      TempRun A Q hf a s₀ log s → OwnStep A Q hf c p s s' → (∀ q, c q = single a q) → (∀ q, p q = 0) →
      s.g.V.heap a = some o → s'.g.L = s.g.L ++ tempEntry a o.1.rc false →
      TempRun A Q hf a s₀ (log ++ [(false, o.1.rc)]) s'
  | own {log : List (Bool × Int)} {s s' : RunState} {c p : Nat → Nat} :
      TempRun A Q hf a s₀ log s → OwnStep A Q hf c p s s' → c a = 0 → TempRun A Q hf a s₀ log s'
  | env {log : List (Bool × Int)} {s s' : RunState} {c p : Nat → Nat} :
      TempRun A Q hf a s₀ log s → OtherStep A Q hf c p s s' → TempRun A Q hf a s₀ log s'

end LeanObjectModel
