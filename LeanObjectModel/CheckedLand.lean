/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps

/-!
# A checked increment's landing (OPSPLIT 3, part 1)

`lean_inc_ref_n(o, n)` (lean.h:721-739), for `n ≤ LEAN_RC_INC_MAX`, on
its thread-shared path makes one sticky decision (`lean_is_unstuck_mt`,
lean.h:686-688, called at 733; it and the `lean_is_st` test before it read
`m_rc` through `lean_internal_get_rc`, a plain load outside TSan builds,
which the `m_rc` premise of docs/TRUST.md models as relaxed) and, when it
passes, one atomic add of `n` (`fetch_sub`): a passed test always adds,
frozen count or not. OPSPLIT 2 split another thread's increment at
its test: `PendStep.staleCheck` opens a record `PendingOp.staleCheck t a`
at the test, and `EnvStale` (an `EnvPrim` step, its increments read at the
current count, then `IncAdjusts`) lands the add, a stale pass consuming the
record. An add that lands at an unfrozen count by the write-first route
(`EnvStepP.prim`, the primitive writing, no adjustment) consumes nothing
there: its record is closed by a separate `PendStep.staleAbort`. (The
legacy relation has another route near the freeze: a stale skip undoing
the write and a pass redoing it, consuming the record.)

The write-first route leaves a state between the add and the close at
which the add has landed and its record is still charged (`Headroom`'s `S`,
`GState.pendStale`). At the freeze the legacy relation so admits a state
that per-state `Headroom` rejects although the runtime never passes through
it: 4094 checks open on a count at `LEAN_RC_STICKY + 1`, one of them
landing a maximal add, leave the count at `LEAN_RC_STICKY + 1 -
LEAN_RC_INC_MAX` with all 4094 still charged
(`tests/LeanObjectModelTests/CheckedLand.lean`, `writeFirst_fails`). The
faithful step lands the add and retires its record at once.

This file defines:
- `IncLand`: the shared shape "a whole primitive, then its increments'
  stale adjustments", generic in the record that a pass consumes (`rec`)
  and in the operations in flight that the adjustments start from (`f`
  of the primitive's). `EnvStale` is its instance at
  `PendingOp.staleCheck` and `id` (`EnvStale.iff_incLand`).
- `CheckedLand t a n`: thread `t`'s checked add of `n` to `a`, its record
  `.staleCheck t a` in flight, as one step: the increment (`EnvPrim`'s
  `Prim.incRefN`, `n` produced at `a`), its passes (only thread `t`'s
  record landing them), all `n` references written (no new skip of
  `a` survives), and the record retired.

Both are trusted (docs/TRUST.md). They are not yet steps of any relation:
the run relations that take them (`EnvStepX`, `OtherStepT`, `OwnStepS`,
`GRunS`) are OPSPLIT 3's next part. Proved here: `CheckedLand` is the
legacy segment `EnvStale` then (if no pass consumed the record) `staleAbort`
(`CheckedLand.legacy`), keeps the global invariant, lowers `a`'s count by exactly `n`
(`CheckedLand.rc_sub`), and retires exactly its record
(`CheckedLand.pend`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- **A whole primitive, then its increments' stale adjustments**
(trusted, docs/TRUST.md; OPSPLIT 3): the primitive as an `EnvPrim` step to
`g₁`, its increments' tests read at the current count, then the counts its
increments touched adjusted (`IncAdjusts`, relative to the state before
the step), a pass authorized by a record `rec t c` of the operations in
flight before the step and erasing it from the current operations if it
is there (it need not be: an earlier pass, or `f`, may have removed it, and
the pass still writes), the adjustments starting from `f` of the primitive's
operations in flight (`EnvPrim` keeps them), nothing else changed.
`EnvStale` is the instance `rec = PendingOp.staleCheck`, `f = id`
(`EnvStale.iff_incLand`); a checked add's landing (`CheckedLand`) the
instance at the landing thread's records, also at `f = id` (`f` acts
before the adjustments, so it decides which records a pass may still find
in the operations it erases from; `CheckedLand` retires its record after
them). -/
def IncLand (A : AddrProfile) (rec : Nat → Nat → PendingOp) (f : List PendingOp → List PendingOp)
    (c p : Nat → Nat) (s s' : GState) : Prop :=
  ∃ g₁ : GState, EnvPrim A c p s g₁ ∧
    IncAdjusts A s.V.heap s.L s.pendRel s.D rec s.pend g₁.V g₁.rd g₁.L (f g₁.pend)
      s'.V s'.rd s'.L s'.pend ∧
    s'.held = g₁.held ∧ s'.D = g₁.D ∧ s'.dels = g₁.dels ∧ s'.raw = g₁.raw ∧ s'.resv = g₁.resv ∧
    s'.marks = g₁.marks

/-- `EnvStale` is `IncLand` at another thread's records, the operations in
flight as the primitive leaves them. -/
theorem EnvStale.iff_incLand {c p : Nat → Nat} {s s' : GState} :
    EnvStale A c p s s' ↔ IncLand A PendingOp.staleCheck id c p s s' := Iff.rfl

/-- **Thread `t`'s checked add landing** (trusted, docs/TRUST.md; OPSPLIT
3: the checked add lands as one step): `lean_inc_ref_n(a, n)`, `1 ≤ n ≤ LEAN_RC_INC_MAX`,
whose relaxed test passed (lean.h:686-688, 733), its record
`PendingOp.staleCheck t a` in flight (`PendStep.staleCheck`) and the only
one of `t` for `a`, its add (lean.h:735-739) landing as one step on a
multi-threaded count (below 0, above `LEAN_RC_STUCK_ST`: the
`fetch_sub` of a count its test read as thread-shared, frozen since or
not):
- the increment read at the current count (`EnvPrim`, `Prim.incRefN`:
  nothing consumed, `n` produced at `a`, so the primitive is the
  increment of `a` by `n`, `CheckedLand.prim_inc`), its skips then made
  writes by passes (`IncAdjusts`, at thread `t`'s records only), all `n`
  references written: the ledger after is the ledger before (no skip
  of the step's survives, and no other entry moves), so the count after
  is `n` lower (`CheckedLand.rc_sub`);
- the record retired with the add: a pass landed it (the adjustments'
  operations in flight are those before less it), or none did (they are
  those before), and either way the operations in flight after are those
  before less the record.
At a frozen count the passes' guard (`IncAdjust.pass`: each write stays
above `LEAN_RC_STUCK_ST`) is a premise here as it is there: a landing
that would take the count to `LEAN_RC_STUCK_ST` or below has no step, the
state before being one `Headroom` excludes (`IncAdjust.guard_of_headroom`).
A zero-size call (`lean_inc_ref_n(a, 0)`, whose passed test is followed by
`fetch_sub(0)`, still a read-modify-write of `m_rc` at runtime, leaving its
bytes unchanged) is outside this step's scope: in this rely model its
landing is represented by `PendStep.staleAbort`, which asks nothing of the
count word (an over-approximation, sound for the rely, as `staleAbort` is).
The record stores no size, so the relations do not enforce that a
zero-size call's record is closed that way.
Against the legacy relation it is the `EnvStale` step and, if no pass
consumed the record, `PendStep.staleAbort` after it
(`CheckedLand.legacy`: some legacy segment exists, not that it takes the
write-first route). On that route (the add landed by `EnvStepP.prim`, then
`staleAbort`) the state between has the add landed and its record still
charged (`Headroom`'s `S`), which `CheckedLand` has no state for; near the
freeze the legacy segment can instead be one `EnvStale` step (a stale skip
undoing a unit and a pass redoing it, consuming the record), with no such
state. -/
def CheckedLand (A : AddrProfile) (t a n : Nat) (s s' : GState) : Prop :=
  s.pend.count (.staleCheck t a) = 1 ∧ 1 ≤ n ∧ n ≤ Layout.rcIncMax ∧
    (∃ o, s.V.heap a = some o ∧ o.1.rc < 0 ∧ Layout.rcStuckSt < o.1.rc) ∧
    ∃ s₂ : GState,
      IncLand A (fun _ c => .staleCheck t c) id (fun _ => 0) (fun q => if q = a then n else 0) s s₂ ∧
      (s₂.pend = s.pend ∨ s₂.pend = s.pend.erase (.staleCheck t a)) ∧
      s₂.L = s.L ∧
      s' = { s₂ with pend := s.pend.erase (.staleCheck t a) }

/-- `lean_inc_ref_n`'s count less its skips, on a multi-threaded count and
`n ≤ LEAN_RC_INC_MAX`: the count `n` lower, whether the increment wrote
(unfrozen) or skipped (frozen). -/
theorem incRefN_sub_incSkipped {rc : Int} {n : Nat} (h0 : rc < 0) (h1 : Layout.rcStuckSt < rc)
    (hn : n ≤ Layout.rcIncMax) : incRefN rc n - (incSkipped rc n : Int) = rc - n := by
  have hS : Layout.rcSticky = -2147483648 + 0x10000000 := by decide
  have hU : Layout.rcStuckSt = -2147483648 + 0x10000 := by decide
  have hM : Layout.rcIncMax = 0x10000 := by decide
  rw [hU] at h1; rw [hM] at hn
  have a1 : ¬ (65536 < n) := by omega
  have a2 : ¬ (0 < rc) := by omega
  by_cases hu : -2147483648 + 268435456 < rc
  · have e1 : incRefN rc n = rc - n := by
      have a3 : (decide (rc < 0) && decide (-2147483648 + 268435456 < rc)) = true := by simp; omega
      unfold incRefN wrap32 isUnstuckMt; rw [hM, hS]; simp only [gt_iff_lt, a1, a2, a3, ↓reduceIte]
      omega
    have e2 : incSkipped rc n = 0 := by
      have b1 : rc < 0 ∧ -2147483648 + 65536 < rc := ⟨h0, by omega⟩
      have b2 : ¬ (0 < rc - n) := by omega
      have b3 : rc - n < 0 ∧ -2147483648 + 65536 < rc - n := ⟨by omega, by omega⟩
      unfold incSkipped; rw [e1]; unfold rawCount; rw [hU]
      simp only [a2, b1, b2, b3, ↓reduceIte, and_self]; omega
    rw [e1, e2]; simp
  · have e1 : incRefN rc n = rc := by
      have a3 : (decide (rc < 0) && decide (-2147483648 + 268435456 < rc)) = false := by simp; omega
      unfold incRefN isUnstuckMt; rw [hM, hS]; simp only [gt_iff_lt, a1, a2, a3, ↓reduceIte, Bool.false_eq_true]
    have e2 : incSkipped rc n = n := by
      have b1 : rc < 0 ∧ -2147483648 + 65536 < rc := ⟨h0, by omega⟩
      unfold incSkipped; rw [e1]; unfold rawCount; rw [hU]
      simp only [a2, b1, ↓reduceIte, and_self]; omega
    rw [e1, e2]

/-- Adjustments landing one thread's records are adjustments landing any
thread's. -/
theorem IncAdjusts.of_rec {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {ρ : Type} [DecidableEq ρ] {rec₁ rec₂ : Nat → Nat → ρ} {P₀ : List ρ}
    (hr : ∀ t c, ∃ t', rec₁ t c = rec₂ t' c)
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {P P' : List ρ}
    (h : IncAdjusts A H₀ L₀ pr D rec₁ P₀ V rd L P V' rd' L' P') :
    IncAdjusts A H₀ L₀ pr D rec₂ P₀ V rd L P V' rd' L' P' := by
  induction h with
  | refl => exact .refl
  | tail _ h₁ ih =>
    refine .tail ih ?_
    cases h₁ with
    | pass hD ho hneg hg hw hap hlt hperm hu hm hcap =>
      rename_i c t _
      obtain ⟨t', e⟩ := hr t c
      rw [e] at hm ⊢
      exact .pass hD ho hneg hg hw hap hlt hperm hu hm hcap
    | skip hD ho ho₀ hg hle hneg hpr hw hap hu => exact .skip hD ho ho₀ hg hle hneg hpr hw hap hu

namespace CheckedLand

variable {t a n : Nat} {s s' : GState}

/-- The step before retiring the record is `EnvStale`'s. -/
theorem envStale (h : CheckedLand A t a n s s') :
    ∃ s₂ : GState, EnvStale A (fun _ => 0) (fun q => if q = a then n else 0) s s₂ ∧
      (s₂.pend = s.pend ∨ s₂.pend = s.pend.erase (.staleCheck t a)) ∧ s₂.L = s.L ∧
      s' = { s₂ with pend := s.pend.erase (.staleCheck t a) } := by
  obtain ⟨-, -, -, -, s₂, ⟨g₁, hp, ha, hrest⟩, hP, hk, e⟩ := h
  exact ⟨s₂, ⟨g₁, hp, ha.of_rec fun _ _ => ⟨t, rfl⟩, hrest⟩, hP, hk, e⟩

/-- **The legacy segment** (`CheckedLand` against OPSPLIT 2's relation):
a checked landing is an `EnvStale` step, then, if no pass landed the
record, a `PendStep` (the `staleAbort`) that only erases the record. -/
theorem legacy (h : CheckedLand A t a n s s') :
    ∃ s₂ : GState, EnvStale A (fun _ => 0) (fun q => if q = a then n else 0) s s₂ ∧
      (s' = s₂ ∨ PendStep A (fun _ => 0) (fun _ => 0) s₂ s' ∧ .staleCheck t a ∈ s₂.pend ∧
        s' = { s₂ with pend := s₂.pend.erase (.staleCheck t a) }) := by
  have hm : .staleCheck t a ∈ s.pend := List.count_pos_iff.mp (by rw [h.1]; omega)
  obtain ⟨s₂, hs, hP, -, e⟩ := h.envStale
  refine ⟨s₂, hs, ?_⟩
  rcases hP with hP | hP
  · subst e
    exact .inr ⟨.staleAbort (by rw [hP]; exact hm) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hP]),
      by rw [hP]; exact hm, by rw [hP]⟩
  · subst e; rw [← hP]; exact .inl rfl

theorem inv (h : CheckedLand A t a n s s') : s'.Inv := by
  obtain ⟨s₂, hs, -, -, e⟩ := h.envStale
  subst e; exact hs.inv

theorem held (h : CheckedLand A t a n s s') :
    s'.held = fun q => s.held q + (if q = a then n else 0) := by
  obtain ⟨s₂, hs, -, -, e⟩ := h.envStale
  subst e; rw [show ({ s₂ with pend := _ } : GState).held = s₂.held from rfl, hs.held]
  funext q; omega

/-- **It retires exactly its record**: the operations in flight after are
those before less `.staleCheck t a`. -/
theorem pend (h : CheckedLand A t a n s s') : s'.pend = s.pend.erase (.staleCheck t a) := by
  obtain ⟨-, -, -, -, s₂, -, -, -, e⟩ := h; subst e; rfl

/-- The primitive is the increment of `a` by `n`. -/
theorem prim_inc {c p : Nat → Nat} {g : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (hc : c = fun _ => 0) (hp : p = fun q => if q = a then n else 0)
    (hn : 1 ≤ n) (h : Prim A c p g V' rd' L') :
    ∃ o, a ∉ g.D ∧ g.V.heap a = some o ∧ IncRefN a n g.V g.rd (.ok (V', rd')) ∧
      L' = g.L ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a) := by
  have hsg : ∀ x, single x ≠ fun _ => 0 := fun x e => by
    have := congrFun e x; simp at this
  cases h with
  | incRefN hD ho _hR _hW _hA _hlt hi =>
    rename_i a' n' o
    have e := congrFun hp a'
    by_cases ha : a' = a
    · subst ha
      have : n' = n := by simpa using e
      subst this; exact ⟨o, hD, ho, hi, rfl⟩
    · have e' := congrFun hp a
      simp [Ne.symm ha] at e'; omega
  | scratch => have := congrFun hp a; simp at this; omega
  | decRefLive => exact absurd hc (hsg _)
  | decRef => exact absurd hc (hsg _)
  | decRefCold => exact absurd hc (hsg _)
  | freeObject => exact absurd hc (hsg _)
  | miFree => exact absurd hc (hsg _)
  | copySarray => exact absurd hc (hsg _)
  | copyString => exact absurd hc (hsg _)
  | copyArray => exact absurd hc (hsg _)
  | sarrayEnsure => exact absurd hc (hsg _)
  | stringEnsure => exact absurd hc (hsg _)
  | arrayEnsure => exact absurd hc (hsg _)

/-- **All `n` references written**: `a`'s count after is the increment's
count less the increment's skips (`incRefN rc n - incSkipped rc n`), the
skips it recorded all made writes by passes. -/
theorem rc_eq (h : CheckedLand A t a n s s') {o o' : Obj} (ho : s.V.heap a = some o)
    (ho' : s'.V.heap a = some o') :
    o'.1.rc = incRefN o.1.rc n - (incSkipped o.1.rc n : Int) := by
  have hn := h.2.1
  obtain ⟨s₂, ⟨g₁, hp, ha, -⟩, -, hk, e⟩ := h.envStale
  subst e
  obtain ⟨o₁, -, ho₁, hi, hL⟩ := prim_inc rfl rfl hn hp.1
  rw [ho] at ho₁; cases ho₁
  obtain ⟨o₂, hb, hV, -⟩ := hi
  rw [ho] at hb; cases hb
  have hg : g₁.V.heap a = some ({ o.1 with rc := incRefN o.1.rc n }, o.2) := by
    rw [hV]; simp [LeanHeap.setRc, ho]
  have h2 := ha.rc_sub_count a hg ho'
  rw [hL, List.count_append, List.count_replicate_self] at h2
  change o'.1.rc - (s₂.L.count (.skippedInc a) : Int) = _ at h2
  rw [hk] at h2
  push_cast at h2
  omega

/-- **The count `n` lower**: a checked landing on a multi-threaded count
subtracts `n`, frozen count or not. -/
theorem rc_sub (h : CheckedLand A t a n s s') {o o' : Obj} (ho : s.V.heap a = some o)
    (ho' : s'.V.heap a = some o') : o'.1.rc = o.1.rc - n := by
  obtain ⟨o₀, ho₀, h0, h1⟩ := h.2.2.2.1
  rw [ho] at ho₀; cases ho₀
  rw [h.rc_eq ho ho', incRefN_sub_incSkipped h0 h1 h.2.2.1]

end CheckedLand

end LeanObjectModel
