/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigTempLive

/-!
# The sign of a big-number call's temporary residue (milestone 5)

At the call's boundary the temporaries' residue (`BigTempLive.boundary`,
`TempRun.boundary`) is the surplus of skipped drops over skipped
increments, or the reverse. Here its sign: at a closed log
(`tempExcess = 0`) the skipped increments are at most the skipped drops,
so the residue is `d - i` `skippedDrop`s, the increments leaked to the
sticky-drop band, and no `skippedInc`.

That needs the counts' history, which a state does not record:
- `SkipsOrdered a log`, the history premise (trusted, docs/TRUST.md):
  each increment records at most one skip, and every drop after a
  skipped increment skips. A count frozen at a skipped increment that
  stays frozen gives it. A frozen argument marked persistent between a
  skipped increment and its drop breaks it: the drop finds `0`, writes
  nothing and records nothing, and the skipped increment is left over
  (`d < i`). So the premise is needed, and it is what rules that history
  out;
- `tempLogSkips_sign`: under it, at a closed `TempWord` log, `i ≤ d`
  (before the first skipped increment none; from it on every drop
  skips, and the drops after it are at least the increments after it);
- `BigTempLive.boundary_sign`: at a state of the window, the invariant
  holds with the temporaries' entries exactly when with `d - i`
  `skippedDrop`s in their place.

In the whole-primitive model the premise holds of every labelled run
for a protected argument, so it is not assumed there
(`TempRun.history`, `SkipsOrdered.of_frozen`, `TempRun.boundary_sign`):
a protected frozen count stays frozen (`OwnStep.frozen`,
`OtherStep.frozen`: no step marks a protected object, `EnvStep.mark`
requires its marked objects outside `Q`, and every other step moves its
count by `MtMove`, which keeps the frozen band), a holder's drop at a
frozen count leaves it (`decRef_frozen`), and a temporary increment that
skips finds a frozen count (at a positive count the protected object is
single-threaded, and no `OwnStep` writes it, `OwnStep.stQ`;
`FrozenStays`, `IncSkipsFrozen`). The persistent-marking history above
is that of an unprotected argument, or of the atomic model's split
check and commit, neither a `TempRun`.
-/

@[expose] public section

namespace LeanObjectModel

/-- **The history premise of the residue's sign** (trusted,
docs/TRUST.md), on a log of temporary steps on `a`, each with the count
it found: each increment records at most one skip (at most one
`skippedInc`: `incSkipped rc 1 ≤ 1`, true of every count in range), and
every drop after a skipped increment skips (records its `skippedDrop`).
A count frozen at a skipped increment that stays frozen gives it; a
frozen argument marked persistent between a skipped increment and its
drop (whose drop then finds `0` and writes nothing, recording nothing)
breaks it. -/
def SkipsOrdered (a : Nat) (log : List (Bool × Int)) : Prop :=
  (∀ e ∈ log, e.1 = true → incSkipped e.2 1 ≤ 1) ∧
  ∀ l₁ l₂, log = l₁ ++ l₂ → InFlight.skippedInc a ∈ tempLogSkips a l₁ →
    ∀ e ∈ l₂, e.1 = false → InFlight.skippedDrop a ∈ tempEntry a e.2 false

end LeanObjectModel
