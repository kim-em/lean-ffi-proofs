/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.StaleInc

/-!
# Tests for `CheckedLand` (OPSPLIT 3, part 1)

- **The write-first crossing** (`writeFirst_fails`): 4094 checks in
  flight on a count at `LEAN_RC_STICKY + 1` are within `Headroom`. One of
  them landing a maximal add at the legacy relation's pace (the add first,
  its record closed by a later `staleAbort`) passes through a state that
  `Headroom` rejects, all 4094 records still charged. Landing and retiring
  at once (`CheckedLand`) keeps it.
- **An unfrozen landing** (`land_u`): thread 0's checked increment of the
  box at `LEAN_RC_STICKY + 1` lands at `LEAN_RC_STICKY`, the crossing,
  its record retired in the same step. The legacy relation reaches the
  same state only through `u₁`, at which the add has landed and the
  record is still charged (`u₁_charged`).
- **A frozen landing** (`land_e`): thread 0's checked increment of the
  box frozen at `LEAN_RC_STICKY` (its test having read an older, unfrozen
  count), the modelled skip made a write by a pass, which lands thread
  0's record.
-/

namespace LeanObjectModelTests.CheckedLand

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.GetSplit (Vw rdR setRc_Vw countWord_Vw apart_Vw gx gx_extent lw pendRel_T)
open LeanObjectModelTests.StaleInc (S LS pInc held_inc e₀ e₁ e₂ envInc_prim)
open LeanObjectModelTests.StaleInc.Charge (H H_eq K)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The write-first crossing -/

/-- **The legacy relation's write-first crossing breaks per-state
`Headroom`; the atomic landing does not.** 4094 checks in flight at
`LEAN_RC_STICKY + 1` are within the bound. A maximal add landing there
with every record still charged is not (the legacy `EnvStepP.prim` step
before its `staleAbort`), and the same add landing with its own record
retired is (`CheckedLand`). -/
theorem writeFirst_fails :
    Headroom (H (Layout.rcSticky + 1)) [] [] (K 4094) ∧
    ¬ Headroom (H (Layout.rcSticky + 1 - Layout.rcIncMax)) [] [] (K 4094) ∧
    Headroom (H (Layout.rcSticky + 1 - Layout.rcIncMax)) [] [] (K 4093) := by
  refine ⟨fun c o hc _ _ _ => ?_, fun h => ?_, fun c o hc _ _ _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := H_eq hc
    exact ⟨by decide, fun _ => by decide⟩
  · have := (h 0x40 _ rfl (by simp) (by decide) (by decide)).1
    revert this; decide
  · obtain ⟨rfl, rfl⟩ := H_eq hc
    exact ⟨by decide, fun _ => by decide⟩

/-! ## An unfrozen landing: the crossing -/

/-- The box at `LEAN_RC_STICKY + 1`, thread 0's check of it in flight. -/
def u₀ : GState :=
  ⟨Vw (S + 1) gx, rdR (S + 1), heldOf [(0x40, 1)], LS (S + 1), [], [], [], [], [],
    [.staleCheck 0 0x40]⟩

/-- The increment as modelled at the current count: a write, to
`LEAN_RC_STICKY`; thread 0's record still in flight. -/
def u₁ : GState :=
  ⟨Vw S gx, setRcBytes (rdR (S + 1)) S, heldOf [(0x40, 2)],
    LS (S + 1) ++ List.replicate (incSkipped (RelySteps.box (S + 1)).1.rc 1) (.skippedInc 0x40),
    [], [], [], [], [], [.staleCheck 0 0x40]⟩

/-- The landing with its record retired. -/
def u₂ : GState := { u₁ with pend := [] }

theorem inv_u₀ : u₀.Inv :=
  ⟨globalCount_of_check (l := lw (S + 1) gx) (hl := [(0x40, 1)]) (L := LS (S + 1)) (by decide),
    fun _ h => by cases h⟩

theorem inc_u₁ : IncRefN 0x40 1 u₀.V u₀.rd (.ok (u₁.V, u₁.rd)) :=
  ⟨RelySteps.box (S + 1), rfl, by
      show Vw S gx = { Vw (S + 1) gx with
        heap := (Vw (S + 1) gx).heap.setRc 0x40 (incRefN (RelySteps.box (S + 1)).1.rc 1) }
      rw [show incRefN (RelySteps.box (S + 1)).1.rc 1 = S by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

/-- **The modelled increment** (`EnvPrim`, `Prim.incRefN`): at the unfrozen
count, a write, to `LEAN_RC_STICKY`. -/
theorem prim_u : EnvPrim A (fun _ => 0) pInc u₀ u₁ := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) u₀ u₁.V u₁.rd u₁.L :=
    .incRefN (o := RelySteps.box (S + 1)) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gx_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gx_extent) (by decide) inc_u₁
  obtain ⟨o, ho, hinv⟩ := inv_u₀.incRefN (a := 0x40) (n := 1) List.not_mem_nil
    (fun o ho => by cases ho; unfold RcRange; decide) inc_u₁
  cases ho
  refine ⟨hp, funext held_inc, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have e : heldOf [(0x40, 2)] = fun c => u₀.held c + if c = 0x40 then 1 else 0 :=
    funext fun q => by rw [held_inc]; try simp [u₀, pInc]
  unfold GState.Inv; rw [show u₁.held = heldOf [(0x40, 2)] from rfl, e]; exact hinv

/-- **Thread 0's checked add landing at the crossing** (`CheckedLand`): the
count written to `LEAN_RC_STICKY`, the record retired with it. -/
theorem land_u : CheckedLand A 0 0x40 1 u₀ u₂ :=
  ⟨by decide, Nat.le_refl _, by decide, u₁, ⟨u₁, prim_u, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    .inl rfl, by decide, rfl⟩

/-- **The legacy relation's intermediate state**: after the legacy
`EnvStepP.prim` step the add has landed at `LEAN_RC_STICKY` and thread 0's
record is still charged (`GState.pendStale`). -/
theorem u₁_charged : u₁.V.heap 0x40 = some (RelySteps.box S) ∧ u₁.pendStale 0x40 = 1 ∧
    u₂.pendStale 0x40 = 0 := by
  refine ⟨rfl, by decide, by decide⟩

/-- The landing writes exactly its one reference (`CheckedLand.rc_eq`). -/
example : (RelySteps.box S).1.rc =
    incRefN (RelySteps.box (S + 1)).1.rc 1 - (incSkipped (RelySteps.box (S + 1)).1.rc 1 : Int) :=
  land_u.rc_eq rfl rfl

/-! ## A frozen landing -/

/-- The stale pass of `StaleInc.pass_e`, landing thread 0's record only. -/
theorem pass_e₀ : IncAdjust A e₀.V.heap e₀.L e₀.pendRel e₀.D (fun _ c => PendingOp.staleCheck 0 c)
    e₀.pend e₁.V e₁.rd e₁.L e₁.pend e₂.V e₂.rd e₂.L e₂.pend :=
  .pass (o := RelySteps.box S) (t := 0) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx_extent) (by decide)
    (by decide)
    ⟨RelySteps.box S, rfl, by
        show Vw (S - 1) gx = { Vw S gx with heap := (Vw S gx).heap.setRc 0x40 ((RelySteps.box S).1.rc - 1) }
        rw [show (RelySteps.box S).1.rc - 1 = S - 1 from rfl, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (by decide) ⟨RelySteps.box S, rfl, by decide⟩

/-- **Thread 0's checked add landing at the frozen count** (`CheckedLand`):
the modelled skip made the write `LEAN_RC_STICKY - 1` by the pass, which
lands the record. -/
theorem land_e : CheckedLand A 0 0x40 1 e₀ e₂ :=
  ⟨by decide, Nat.le_refl _, by decide, e₂, ⟨e₁, envInc_prim, .tail .refl pass_e₀, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    .inr (by decide), by decide, rfl⟩

/-- Its legacy segment is the one `EnvStepP.stale` step (no `staleAbort`). -/
example : ∃ s₂ : GState, EnvStale A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) e₀ s₂ ∧
    (e₂ = s₂ ∨ PendStep A (fun _ => 0) (fun _ => 0) s₂ e₂) :=
  land_e.legacy

end LeanObjectModelTests.CheckedLand
