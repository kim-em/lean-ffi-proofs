/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.StaleInc
import LeanObjectModelTests.CheckedLand

/-!
# Tests for `TempRunS` (OPSPLIT 3, part 3)

- **A split retain at `LEAN_RC_STICKY + 1`** (`run_u`): the call's passed
  test of the box (`incCheck`, `PendStepX.staleCheck`), then its add
  landing at `LEAN_RC_STICKY`, the crossing (`incLand`,
  `CheckedLand.land_u`): a `TempRunS` run whose log is one written
  retain, with no skip (`run_u_skips`).
- **The race no `TempRun` has** (`run_e`, `land_not_whole`): the call's
  landing at a count frozen since its test (`CheckedLand.land_e`, its
  skip made a write by a pass, the ledger unchanged) is an `incLand`
  step, logged as a write, `[]`. It is no whole-primitive own step
  (`OwnStep`, `TempRun`'s, keeps the operations in flight), and
  `TempRun`'s log of a retain at the count found would record a skip that
  the ledger does not have (`count_log_e`).
- **A stale skip at a released count** (`run_f`): the call's failed test
  that read an older frozen count, the box now at
  `LEAN_RC_STICKY_DROP` (`StaleInc.f₀`, `f₂`): an `incStale` step, one
  `skippedInc`, the one the ledger gains. `TempRun`'s log at the count
  found records none (`count_log_f`).
- **Its residue** (`residue_f`): that skipped increment, then a drop in
  the never-freed band, which skips: `i = d = 1`, the residue empty.
- **No writer of the call's** (`start_rejected`, `fill_rejected`): an own
  step attributing the call no writer (`cw = ⊥`) starts none, so a fill
  parking a temporary, or any writer start parking a temporary or a
  holder, is no `TempRunS` step.
- **Where the stuck scenario is excluded** (`cross_rejected`,
  `cross_stuck`): a checked landing whose pass would take the count to
  `LEAN_RC_STUCK_ST` or below has no step: the pass's guard
  (`IncAdjust.pass`), whose faithfulness to the runtime is the headroom
  premise (`IncAdjust.guard_of_headroom`).
-/

namespace LeanObjectModelTests.TempRunS

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw gx gx_extent)
open LeanObjectModelTests.StaleInc (S SD pInc e₀ e₂ f₀ f₁ f₂ inv_e₀ inv_f₀ envSkip_prim skip_f)
open LeanObjectModelTests.CheckedLand (u₀ u₂ land_u land_e)

private abbrev A : AddrProfile := .aarch64_va48

/-- A state with the call holding `m`. -/
def r (g : GState) (m : Nat → Nat) : RunState := ⟨g, m, fun _ => False, fun _ => False⟩

/-- The call's one reference to the box. -/
def m₀ : Nat → Nat := heldOf [(0x40, 1)]

/-- … and a temporary more. -/
def m₁ : Nat → Nat := fun q => m₀ q + pInc q

abbrev Q : Nat → Prop := fun _ => False
abbrev hf : Nat → Nat := fun _ => 0

theorem pInc_single (q : Nat) : pInc q = single 0x40 q := by
  simp [pInc, single]

theorem access (g : GState) : CallAccessible hf (r g m₀) 0x40 :=
  .root (.inl (by simp [r, m₀, heldOf]))

/-! ## A split retain at `LEAN_RC_STICKY + 1` -/

/-- Before the call's test: the box at `LEAN_RC_STICKY + 1`, no record. -/
def uP : GState := { u₀ with pend := [] }

theorem check_u : PendStepX A (fun _ => 0) (fun _ => 0) uP u₀ :=
  .staleCheck (t := 0) (o := RelySteps.box (S + 1)) (by decide) List.not_mem_nil List.not_mem_nil rfl
    (countWord_Vw _ _ gx_extent (by unfold RcRange; decide)) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem own_check_u : OwnStepS A [] Q Q 0 (fun _ => False) hf (fun _ => 0) (fun _ => 0) (r uP m₀) (r u₀ m₀) :=
  .check check_u rfl (.inl ⟨fun _ _ h => h, .root (.inl (by simp [r, m₀, heldOf]))⟩) rfl rfl rfl
    (GState.callIdle_nil rfl)

theorem own_land_u : OwnStepS A [] Q Q 0 (fun _ => False) hf (fun _ => 0) pInc (r u₀ m₀) (r u₂ m₁) :=
  .land land_u rfl rfl (access u₀) rfl rfl rfl (GState.callIdle_nil rfl)

/-- **The split retain as a labelled run**: the test, then the landing,
one written retain logged. -/
theorem run_u : TempRunS A [] Q Q Q 0 hf 0x40 (r uP m₀) [] 0 false
    [⟨true, fun _ => 0, fun _ => 0, r u₀ m₀⟩, ⟨true, fun _ => 0, pInc, r u₂ m₁⟩] [.inc false] [] 1 false
    (r u₂ m₁) :=
  .incLand (.incCheck .done own_check_u check_u rfl) own_land_u land_u (fun _ => rfl) pInc_single

theorem run_u_skips : tempEvSkips 0x40 [.inc false] = [] := rfl

/-! ## The race no `TempRun` has -/

/-- **The landing at a count frozen since the test, as a labelled run**:
from the open retain, one `incLand` step, logged as a write. -/
theorem run_e : TempRunS A [] Q Q Q 0 hf 0x40 (r e₀ m₀) [] 0 true
    [⟨true, fun _ => 0, pInc, r e₂ m₁⟩] [.inc false] [] 1 false (r e₂ m₁) :=
  .incLand .done (.land land_e rfl rfl (access e₀) rfl rfl rfl (GState.callIdle_nil rfl)) land_e
    (fun _ => rfl) pInc_single

/-- The landing writes the skip back: no entry recorded, as logged. -/
theorem run_e_ledger : e₂.L = e₀.L ∧ tempEvSkips 0x40 [.inc false] = [] := ⟨rfl, rfl⟩

/-- **It is no whole-primitive own step**: those keep the operations in
flight (`OwnStepM.pend_eq`), and the landing retires its record. -/
theorem land_not_whole {c p : Nat → Nat} : ¬ OwnStep A [] Q hf c p (r e₀ m₀) (r e₂ m₁) := fun h => by
  have := h.pend_eq inv_e₀
  simp [r, e₀, e₂] at this

/-- `TempRun`'s log of the retain at the count found, frozen, records a
skip the ledger does not have. -/
theorem count_log_e : tempEntry 0x40 (RelySteps.box S).1.rc true = [.skippedInc 0x40] := by decide

/-! ## A stale skip at a released count -/

theorem stale_f : StaleSkip A 0x40 1 f₀ f₂ :=
  ⟨Nat.le_refl _, f₁, envSkip_prim, .tail .refl skip_f, rfl, rfl, rfl, rfl, rfl, rfl, by
    simp [f₀, f₂, show incSkipped (RelySteps.box SD).1.rc 1 = 0 by decide]⟩

/-- **The stale skip as a labelled run**: one `incStale` step, one
`skippedInc`, the one the ledger gains. -/
theorem run_f : TempRunS A [] Q Q Q 0 hf 0x40 (r f₀ m₀) [] 0 false
    [⟨true, fun _ => 0, pInc, r f₂ m₁⟩] [.inc true] [] 1 false (r f₂ m₁) :=
  .incStale .done (.staleSkip stale_f rfl rfl (access f₀) rfl rfl rfl (GState.callIdle_nil rfl)) stale_f
    (fun _ => rfl) pInc_single

theorem run_f_ledger :
    tempEvSkips 0x40 [.inc true] = [.skippedInc 0x40] ∧ f₂.L = f₀.L ++ [.skippedInc 0x40] :=
  ⟨rfl, stale_f.facts.2.2.2.2.2.2.2.1⟩

/-- `TempRun`'s log of the retain at the count found, unfrozen, records
none. -/
theorem count_log_f : tempEntry 0x40 (RelySteps.box SD).1.rc true = [] := by decide

/-- **The residue after the stale skip and a drop in the band**: the drop
skips too, `i = d = 1`, nothing left. -/
theorem residue_f :
    (tempEvSkips 0x40 [.inc true, .dec SD]).count (.skippedInc 0x40) = 1 ∧
      (tempEvSkips 0x40 [.inc true, .dec SD]).count (.skippedDrop 0x40) = 1 := by
  decide

/-! ## No writer of the call's -/

/-- **An own step attributing the call no writer starts none**
(`OwnStepS.nil_noStart`): so no `TempRunS` step parks a temporary or a
holder in a writer of the call's. -/
theorem start_rejected {Ψ : RetPolicy} {Q₀ Q' : Nat → Prop} {t : Nat} {hf' c p : Nat → Nat}
    {s s' : RunState} (hinv : s.g.Inv) {w : EdgeWriter} (hw : w ∈ s'.g.writers)
    (hn : w.dst ∉ s.g.writers.map (·.dst)) : ¬ OwnStepS A Ψ Q₀ Q' t (fun _ => False) hf' c p s s' :=
  fun h => hn (h.nil_noStart hinv w hw)

/-- A fill of the box, a temporary, into `0x100`. -/
def wT : EdgeWriter := ⟨0x100, .fill 0x40, 1, 0, []⟩

/-- **A fill parking a temporary is no step of the call's.** -/
theorem fill_rejected {c p : Nat → Nat} (m m' : Nat → Nat) :
    ¬ OwnStepS A [] Q Q 0 (fun _ => False) hf c p (r f₀ m) (r { f₀ with pend := [.writer wT] } m') :=
  start_rejected (w := wT) inv_f₀ (by simp [r, GState.writers, PendingOp.writer?])
    (by simp [r, f₀, GState.writers])

/-! ## Where the stuck scenario is excluded -/

/-- **A landing whose pass would cross `LEAN_RC_STUCK_ST` has no step**
(`CheckedLand.stuck_lt`): the count after a landing is above it. -/
theorem cross_rejected {t a n : Nat} {g g' : GState} {o : Obj} (ho : g.V.heap a = some o)
    (hc : o.1.rc - n ≤ Layout.rcStuckSt) : ¬ CheckedLand A t a n g g' := fun h => by
  obtain ⟨-, hself, -⟩ := h.facts
  have := h.stuck_lt (hself o ho).1
  simp only at this
  omega

/-- The box frozen one above `LEAN_RC_STUCK_ST`, the call's record of it in flight. -/
def gX : GState := { e₀ with V := Vw (Layout.rcStuckSt + 1) gx }

/-- **No retain lands on it**: the real-C crossing to a stuck count is no
step of the model. -/
theorem cross_stuck (g' : GState) : ¬ CheckedLand A 0 0x40 1 gX g' :=
  cross_rejected (o := RelySteps.box (Layout.rcStuckSt + 1)) rfl (by decide)

end LeanObjectModelTests.TempRunS
