/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.StaleInc

/-!
# Tests for `CheckedLand` (OPSPLIT 3, part 1)

- **The write-first crossing**, as arithmetic (`writeFirst_fails`) and on
  the relations (`max_land`, `max_legacy`, `max_headroom`): 4094 checks in
  flight on a count at `LEAN_RC_STICKY + 1` are within `Headroom`. One of
  them landing a maximal add through the legacy relation (`EnvStepP.prim`,
  then `PendStep.staleAbort`) passes through a state that `Headroom`
  rejects, all 4094 records still charged. Landing and retiring at once
  (`CheckedLand`) keeps it.
- **An unfrozen landing** (`land_u`): thread 0's checked increment of the
  box at `LEAN_RC_STICKY + 1` lands at `LEAN_RC_STICKY`, the crossing,
  its record retired in the same step. The write-first legacy route,
  constructed here on its own (`prim_u`, then `staleAbort`), goes through
  `u₁`, at which the add has landed and the record is still charged
  (`u₁_charged`). (The legacy relation also has another route: a stale
  skip undoing the write and a pass redoing it, consuming the record, one
  `EnvStale` step.) `CheckedLand.legacy` applied to the landing gives
  some legacy segment (`legacy_u`).
- **A frozen landing** (`land_e`): thread 0's checked increment of the
  box frozen at `LEAN_RC_STICKY` (its test having read an older, unfrozen
  count), the modelled skip made a write by a pass, which lands thread
  0's record; and a batch of two (`land_q`), both skips made writes by
  two passes landing the one record, the partial landing of one
  reference rejected (`partial_q`).
-/

namespace LeanObjectModelTests.CheckedLand

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.GetSplit (Vw rdR setRc_Vw countWord_Vw apart_Vw gx gx_extent lw pendRel_T)
open LeanObjectModelTests.StaleInc (S LS pInc held_inc e₀ e₁ e₂ envInc_prim)
open LeanObjectModelTests.StaleInc.Charge (H H_eq K)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The write-first crossing -/

/-- **The write-first crossing, as arithmetic** (the relations' version is
`max_headroom`): 4094 checks in flight at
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
  ⟨by decide, Nat.le_refl _, by decide, ⟨_, rfl, by decide, by decide⟩, u₁,
    ⟨u₁, prim_u, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, by decide, rfl⟩

/-- **The write-first route's abort leg**: from the legacy intermediate
state, `PendStep.staleAbort` closes thread 0's record. -/
theorem abort_u : PendStep A (fun _ => 0) (fun _ => 0) u₁ u₂ :=
  .staleAbort (t := 0) (a := 0x40) List.mem_cons_self rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The landing's legacy segment (`CheckedLand.legacy`). -/
theorem legacy_u : ∃ s₂ : GState, EnvStale A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) u₀ s₂ ∧
    (u₂ = s₂ ∨ PendStep A (fun _ => 0) (fun _ => 0) s₂ u₂ ∧ .staleCheck 0 0x40 ∈ s₂.pend ∧
      u₂ = { s₂ with pend := s₂.pend.erase (.staleCheck 0 0x40) }) :=
  land_u.legacy

/-- **The legacy relation's intermediate state**: after the legacy
`EnvStepP.prim` step the add has landed at `LEAN_RC_STICKY` and thread 0's
record is still charged (`GState.pendStale`). -/
theorem u₁_charged : u₁.V.heap 0x40 = some (RelySteps.box S) ∧ u₁.pendStale 0x40 = 1 ∧
    u₂.pendStale 0x40 = 0 := by
  refine ⟨rfl, by decide, by decide⟩

/-- The landing lowers the count by its one reference (`CheckedLand.rc_sub`). -/
example : (RelySteps.box S).1.rc = (RelySteps.box (S + 1)).1.rc - 1 :=
  land_u.rc_sub rfl rfl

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
  ⟨by decide, Nat.le_refl _, by decide, ⟨_, rfl, by decide, by decide⟩, e₂,
    ⟨e₁, envInc_prim, .tail .refl pass_e₀, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (by decide), rfl, rfl⟩

/-- Its legacy segment is the one `EnvStale` step, no `staleAbort` after it:
the pass consumed the record. -/
example : EnvStale A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) e₀ e₂ :=
  ⟨e₁, envInc_prim, .tail .refl StaleInc.pass_e, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The landing at the frozen count lowers it by its one reference. -/
example : (RelySteps.box (S - 1)).1.rc = (RelySteps.box S).1.rc - 1 :=
  land_e.rc_sub rfl rfl

/-! ## A frozen batch of two -/

def p2 : Nat → Nat := fun q => if q = 0x40 then 2 else 0

theorem held_2 (q : Nat) :
    heldOf [(0x40, 3)] q = heldOf [(0x40, 1)] q + p2 q - (fun _ => 0) q := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, p2, e, beq_false_of_ne e]

/-- The increment of two as modelled at the frozen count: two skips. -/
def q₁ : GState :=
  ⟨Vw S gx, setRcBytes (rdR S) S, heldOf [(0x40, 3)],
    LS S ++ List.replicate (incSkipped (RelySteps.box S).1.rc 2) (.skippedInc 0x40), [], [], [], [], [],
    [.staleCheck 0 0x40]⟩

/-- One pass: one reference written, the record landed. -/
def q₂ : GState :=
  ⟨Vw (S - 1) gx, setRcBytes (setRcBytes (rdR S) S) (S - 1), heldOf [(0x40, 3)],
    LS S ++ [.skippedInc 0x40], [], [], [], [], [], []⟩

/-- Two passes: both written. -/
def q₃ : GState :=
  ⟨Vw (S - 2) gx, setRcBytes (setRcBytes (setRcBytes (rdR S) S) (S - 1)) (S - 2), heldOf [(0x40, 3)],
    LS S, [], [], [], [], [], []⟩

theorem inc_q₁ : IncRefN 0x40 2 e₀.V e₀.rd (.ok (q₁.V, q₁.rd)) :=
  ⟨RelySteps.box S, rfl, by
      show Vw S gx = { Vw S gx with heap := (Vw S gx).heap.setRc 0x40 (incRefN (RelySteps.box S).1.rc 2) }
      rw [show incRefN (RelySteps.box S).1.rc 2 = S by decide, setRc_Vw],
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem prim_q : EnvPrim A (fun _ => 0) p2 e₀ q₁ := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 2 else 0) e₀ q₁.V q₁.rd q₁.L :=
    .incRefN (o := RelySteps.box S) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gx_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gx_extent) (by decide) inc_q₁
  obtain ⟨o, ho, hinv⟩ := StaleInc.inv_e₀.incRefN (a := 0x40) (n := 2) List.not_mem_nil
    (fun o ho => by cases ho; unfold RcRange; decide) inc_q₁
  cases ho
  refine ⟨hp, funext held_2, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have e : heldOf [(0x40, 3)] = fun c => e₀.held c + if c = 0x40 then 2 else 0 :=
    funext fun q => by rw [held_2]; try simp [e₀, p2]
  unfold GState.Inv; rw [show q₁.held = heldOf [(0x40, 3)] from rfl, e]; exact hinv

theorem pass_q₁ : IncAdjust A e₀.V.heap e₀.L e₀.pendRel e₀.D (fun _ c => PendingOp.staleCheck 0 c)
    e₀.pend q₁.V q₁.rd q₁.L q₁.pend q₂.V q₂.rd q₂.L q₂.pend :=
  .pass (o := RelySteps.box S) (t := 0) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx_extent) (by decide)
    (by decide)
    ⟨RelySteps.box S, rfl, by
        show Vw (S - 1) gx = { Vw S gx with heap := (Vw S gx).heap.setRc 0x40 ((RelySteps.box S).1.rc - 1) }
        rw [show (RelySteps.box S).1.rc - 1 = S - 1 from rfl, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (by decide) ⟨RelySteps.box S, rfl, by decide⟩

theorem pass_q₂ : IncAdjust A e₀.V.heap e₀.L e₀.pendRel e₀.D (fun _ c => PendingOp.staleCheck 0 c)
    e₀.pend q₂.V q₂.rd q₂.L q₂.pend q₃.V q₃.rd q₃.L q₃.pend :=
  .pass (o := RelySteps.box (S - 1)) (t := 0) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx_extent) (by decide)
    (by decide)
    ⟨RelySteps.box (S - 1), rfl, by
        show Vw (S - 2) gx = { Vw (S - 1) gx with
          heap := (Vw (S - 1) gx).heap.setRc 0x40 ((RelySteps.box (S - 1)).1.rc - 1) }
        rw [show (RelySteps.box (S - 1)).1.rc - 1 = S - 2 from rfl, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (by decide) ⟨RelySteps.box S, rfl, by decide⟩

/-- **A frozen batch of two landing on one record** (`CheckedLand`, `n = 2`):
two passes write both references, the first landing thread 0's record. -/
theorem land_q : CheckedLand A 0 0x40 2 e₀ q₃ :=
  ⟨by decide, by decide, by decide, ⟨_, rfl, by decide, by decide⟩, q₃,
    ⟨q₁, prim_q, .tail (.tail .refl pass_q₁) pass_q₂, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (by decide),
    rfl, rfl⟩

/-- **The partial landing is rejected**: one of the two references written
is no checked landing of the batch. -/
theorem partial_q : ¬ CheckedLand A 0 0x40 2 e₀ q₂ := fun h =>
  absurd (h.rc_sub rfl rfl) (by decide)

/-! ## The write-first crossing on the relations -/

/-- The objects of `Vw`: the box and the ref. -/
theorem Vw_eq {rc : Int} {c : Nat} {o : Obj} (h : (Vw rc gx).heap c = some o) :
    (c = 0x40 ∧ o = RelySteps.box rc) ∨ (c = 0x100 ∧ o = gx) := by
  simp only [Vw, lw, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

def Prest : List PendingOp := (List.range' 1 4093).map fun t => .staleCheck t 0x40
/-- 4094 threads' checks of the box in flight: thread 0's and threads 1 to 4093's. -/
def P4094 : List PendingOp := .staleCheck 0 0x40 :: Prest
theorem notin : PendingOp.staleCheck 0 0x40 ∉ Prest := by
  simp only [Prest, List.mem_map, List.mem_range', not_exists, not_and]
  intro t ht e; cases e; omega
theorem count1 : P4094.count (.staleCheck 0 0x40) = 1 := by
  rw [P4094, List.count_cons_self, List.count_eq_zero.mpr notin]
theorem erase1 : P4094.erase (.staleCheck 0 0x40) = Prest := List.erase_cons_head _ _
theorem sum_ones (k st : Nat) : ((List.range' st k).map fun _ => (1 : Nat)).sum = k := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => rw [List.range'_succ, List.map_cons, List.sum_cons, ih]; omega
theorem sumRest : (Prest.map fun op => op.staleChecks 0x40).sum = 4093 := by
  rw [Prest, List.map_map]
  exact sum_ones 4093 1
theorem sumAll : (P4094.map fun op => op.staleChecks 0x40).sum = 4094 := by
  rw [P4094, List.map_cons, List.sum_cons, sumRest]; rfl


def M : Nat := Layout.rcIncMax

def pM : Nat → Nat := fun q => if q = 0x40 then M else 0

theorem held_M (q : Nat) :
    heldOf [(0x40, 1 + M)] q = heldOf [(0x40, 1)] q + pM q - (fun _ => 0) q := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, pM, e, beq_false_of_ne e]

/-- The box at `LEAN_RC_STICKY + 1`, 4094 checks of it in flight. -/
def m₀ : GState :=
  ⟨Vw (S + 1) gx, rdR (S + 1), heldOf [(0x40, 1)], LS (S + 1), [], [], [], [], [], P4094⟩

/-- Thread 0's maximal add landed (the legacy `EnvStepP.prim` step), all
4094 records still in flight. -/
def m₁ : GState :=
  ⟨Vw (S + 1 - M) gx, setRcBytes (rdR (S + 1)) (S + 1 - M), heldOf [(0x40, 1 + M)],
    LS (S + 1) ++ List.replicate (incSkipped (RelySteps.box (S + 1)).1.rc M) (.skippedInc 0x40),
    [], [], [], [], [], P4094⟩

/-- The same add landed with thread 0's record retired. -/
def m₂ : GState := { m₁ with pend := P4094.erase (.staleCheck 0 0x40) }

theorem inv_m₀ : m₀.Inv :=
  ⟨globalCount_of_check (l := lw (S + 1) gx) (hl := [(0x40, 1)]) (L := LS (S + 1)) (by decide),
    fun _ h => by cases h⟩

theorem inc_m₁ : IncRefN 0x40 M m₀.V m₀.rd (.ok (m₁.V, m₁.rd)) :=
  ⟨RelySteps.box (S + 1), rfl, by
      show Vw (S + 1 - M) gx = { Vw (S + 1) gx with
        heap := (Vw (S + 1) gx).heap.setRc 0x40 (incRefN (RelySteps.box (S + 1)).1.rc M) }
      rw [show incRefN (RelySteps.box (S + 1)).1.rc M = S + 1 - M by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem prim_m : EnvPrim A (fun _ => 0) pM m₀ m₁ := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then M else 0) m₀ m₁.V m₁.rd m₁.L :=
    .incRefN (o := RelySteps.box (S + 1)) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gx_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gx_extent) (by decide) inc_m₁
  obtain ⟨o, ho, hinv⟩ := inv_m₀.incRefN (a := 0x40) (n := M) List.not_mem_nil
    (fun o ho => by cases ho; unfold RcRange; decide) inc_m₁
  cases ho
  refine ⟨hp, funext held_M, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have e : heldOf [(0x40, 1 + M)] = fun c => m₀.held c + if c = 0x40 then M else 0 :=
    funext fun q => by rw [held_M]; try simp [m₀, pM]
  unfold GState.Inv; rw [show m₁.held = heldOf [(0x40, 1 + M)] from rfl, e]; exact hinv

/-- **Thread 0's maximal checked add landing at the crossing**
(`CheckedLand`, `n = LEAN_RC_INC_MAX`). -/
theorem max_land : CheckedLand A 0 0x40 M m₀ m₂ :=
  ⟨count1, by decide, Nat.le_refl _, ⟨_, rfl, by decide, by decide⟩, m₁,
    ⟨m₁, prim_m, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, by decide, rfl⟩

/-- **The same landing through the legacy relation**: the `EnvStepP.prim`
step to `m₁`, then `PendStep.staleAbort` closing thread 0's record. -/
theorem max_legacy : EnvPrim A (fun _ => 0) pM m₀ m₁ ∧ PendStep A (fun _ => 0) (fun _ => 0) m₁ m₂ :=
  ⟨prim_m, .staleAbort (t := 0) (a := 0x40) List.mem_cons_self rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩


/-- **Per-state `Headroom` at the run's own states**: it holds before the
landing and after `CheckedLand`, and fails at the legacy relation's
intermediate state `m₁`, the add landed with all 4094 records charged. -/
theorem max_headroom :
    Headroom m₀.V.heap m₀.L m₀.D m₀.pendStale ∧ ¬ Headroom m₁.V.heap m₁.L m₁.D m₁.pendStale ∧
    Headroom m₂.V.heap m₂.L m₂.D m₂.pendStale := by
  have k0 : m₀.pendStale 0x40 = 4094 := by
    unfold GState.pendStale; exact sumAll
  have k1 : m₁.pendStale 0x40 = 4094 := by
    unfold GState.pendStale; exact sumAll
  have k2 : m₂.pendStale 0x40 = 4093 := by
    have e : m₂.pend = Prest := erase1
    unfold GState.pendStale; rw [e]; exact sumRest
  refine ⟨fun c o hc _ h0 _ => ?_, fun h => ?_, fun c o hc _ h0 _ => ?_⟩
  · rcases Vw_eq hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [k0]; exact ⟨by decide, fun _ => by decide⟩
    · exact absurd h0 (by decide)
  · have := (h 0x40 _ rfl (by simp [m₁]) (by decide) (by decide)).1
    rw [k1] at this; revert this; decide
  · rcases Vw_eq hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [k2]; exact ⟨by decide, fun _ => by decide⟩
    · exact absurd h0 (by decide)

end LeanObjectModelTests.CheckedLand
