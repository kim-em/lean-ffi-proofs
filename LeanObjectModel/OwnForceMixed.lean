/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnForceShared

/-!
# Forcing a thunk shared during its forcing (milestone 5)

`lean_thunk_get_core(t)` (v4.38.0-rc1, object.cpp:543-583) decides
`mark_mt` on the result by re-reading `!is_unshared(t)` after the
application (object.cpp:566). A thunk unshared at its claim and shared
at its store takes a mixed path: the single-threaded claim
(`OwnStepM.thunkClaim`), then something the call does shares the thunk
(its own `lean_mark_mt` of an object reaching it, the frame's
reference to it parked, `OwnStepM.walk`), then the result's marking
and the shared-path store (`OwnStepM.thunkValueShared`).

- `ThunkForceShared.ShareWalk`: a run with the thunk protected, then
  the call's own walk reserving it, the thunk unprotected for exactly
  the walk's span;
- `ThunkForceShared.ShareWalk.protect`: at the walk's finish the thunk
  is shared, its body kept, and protected again (`Discipline.protect`,
  its premises derived: the walk adds no skipped increment or
  undercounting reset of the thunk, `GRun.ledgerClean`);
- `ThunkForceShared.MixedOutcome`: the mixed path's phases, as
  `ThunkForceShared.Outcome` takes the shared path's;
- `ThunkForceShared.mixedRunAt`, `ThunkForceShared.mixedRunApply`: the
  phases as one run, ending in the discipline;
- `ThunkForceShared.shareThenWin`: the call shares a lent unshared
  thunk itself, then forces it as the shared path's winner.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The ledger about one object across a walk -/

/-- No skipped increment and no undercounting reset about `x`
(`Discipline.skipped` and `undercount`'s concern, of an object at a
tracked count). -/
def LedgerClean (x : Nat) (L : List InFlight) : Prop :=
  L.count (.skippedInc x) = 0 ∧ ∀ d, .reset x d ∈ L → 0 ≤ d

/-! ## The call's own walk sharing a thunk -/

/-- **The call's own `lean_mark_mt` sharing the thunk `t`** (derived),
from `κ` to `v₁`: a run of the call among other threads with `t`
protected (`Q t`), ending idle at `u₁`; then the call's own walk with
`t` no longer protected (its protected objects `Q` but `t`: a protected
object no marking reserves, `Discipline.reserved`), as
`MarkMtCall.realize_ret` takes it (a start from idle, the call's own
steps that keep it marking among other threads', a finish back to idle
at `v₁`), whose record, of the call's, reserves `t`. The thunk is
unprotected for exactly the walk's span, while the call's record
reserves it, so no other thread changes it (`OtherStep.reserved`); the
frame's reference to it is parked by the walk (`OwnStepM.walk`'s
`calls`, bounded by `mine + hf`). The walk's root is any object
reaching `t`: `t` itself, or, as when the call stores into a
multi-threaded `IO.Ref` (`lean_st_ref_set` marks the value it stores),
an object whose graph includes it. -/
def ThunkForceShared.ShareWalk (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (t : Nat)
    (κ v₁ : RunState) : Prop :=
  ∃ (c₀ p₀ c₃ p₃ c₄ p₄ c₅ p₅ : Nat → Nat) (u₁ s₀ s₁ : RunState),
    GRun (OwnStep A Q hf) (OtherStep A Q hf) c₀ p₀ κ u₁ ∧ u₁.g.CallIdle ∧
    OwnStep A (fun a => Q a ∧ a ≠ t) hf c₃ p₃ u₁ s₀ ∧ ¬ s₀.g.CallIdle ∧
    GRun (fun c p a b => OwnStep A (fun a => Q a ∧ a ≠ t) hf c p a b ∧ ¬ b.g.CallIdle)
      (OtherStep A (fun a => Q a ∧ a ≠ t) hf) c₄ p₄ s₀ s₁ ∧
    OwnStep A (fun a => Q a ∧ a ≠ t) hf c₅ p₅ s₁ v₁ ∧ v₁.g.CallIdle ∧
    ∃ rec ∈ s₀.g.marks, rec.byCall = true ∧ t ∈ rec.res

/-! ## The mixed path's outcome -/

/-- **The outcome of the mixed path** (derived; `lean_thunk_get_core`
on a thunk unshared at its claim and shared at its store,
object.cpp:548-569): from `σ`, through the walk's finish `v₁` and the
application's end `u₀`, to `u`, with the thunk `t` forced to `r` (never
null) and the call holding what it held:
- `t` unshared and unforced with closure `c` at `σ`, the exchange
  (`rd₁`) as one of the call's own steps from `σ`
  (`OwnStepM.thunkClaim`, its single-threaded in-place update);
- the call's own walk sharing `t` (`ShareWalk`, from the claim to
  `v₁`), with `t` protected but for the walk's span;
- a run of the call among other threads with `t` protected again from
  `v₁` to `u₀`, the call holding the result there and idle;
- the result's marking (`MarkPhase`, from `u₀` to `v`), and the store of
  `r` at `v` on the shared path, `t` still both slots null there, as one
  of the call's own steps from `v` to `u`.

The phases compose into one run (`ThunkForceShared.MixedOutcome.run`).
The closure's application is the runs before and after the walk
(`ShareWalk`'s prefix and the run to `u₀`), so the runtime's order (the
closure's code sharing `t` part way through) is an instance; that the
runs are the closure's code by its contract is the corollary
`ThunkForceShared.mixedRunApply`'s, for an application wholly after
the walk (a code contract has no marking step, `CallStep`). -/
def ThunkForceShared.MixedOutcome (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (t r : Nat)
    (σ v₁ u₀ u : RunState) : Prop :=
  r ≠ 0 ∧ u.mine = σ.mine ∧ (∃ hdr size, u.g.V.heap t = some (hdr, .sealed .thunk size [r, 0])) ∧
  ∃ (hdr : ObjHdr) (size c : Nat) (rd₁ : ByteReader) (v : RunState) (hdr₂ : ObjHdr),
    σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) ∧ c ≠ 0 ∧ isUnshared hdr.rc = true ∧
    WritesOnly σ.g.rd rd₁ (t + 16) 8 ∧ WordAt rd₁ (t + 16) 0 ∧
    (∃ c₁ p₁, OwnStepM A (fun a => Q a ∧ a ≠ t) Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁)) ∧
    ThunkForceShared.ShareWalk A Q hf t (σ.thunkClaim t hdr size c rd₁) v₁ ∧
    (∃ c₂ p₂, GRun (OwnStep A Q hf) (OtherStep A Q hf) c₂ p₂ v₁ u₀) ∧
    (∀ q, u₀.mine q = σ.mine q + resultRefs r q) ∧ u₀.g.CallIdle ∧
    ThunkForceShared.MarkPhase A Q hf r u₀ v ∧ v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
    u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
    ∃ c₅ p₅, OwnStepM A (fun a => Q a ∧ a ≠ t) Q hf c₅ p₅ v u

end LeanObjectModel
