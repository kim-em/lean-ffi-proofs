/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.StaleInc
import LeanObjectModelTests.CheckedLand
import LeanObjectModelTests.OP3Writers

/-!
# Tests for `TempRunS` (OPSPLIT 3, part 3)

- **A split retain at `LEAN_RC_STICKY + 1`** (`run_u`): the call's passed
  test of the box (`incCheck`, `PendStepX.staleCheck`), then its add
  landing on `LEAN_RC_STICKY + 1` and moving it to `LEAN_RC_STICKY`, the crossing (`incLand`,
  `CheckedLand.land_u`): a `TempRunS` run whose log is one written
  retain, with no skip (`run_u_skips`).
- **A landing at a frozen count, landing only** (`run_e`,
  `land_not_whole`): from a state already frozen with the call's record in
  flight (`k₀ = true`), its landing (`CheckedLand.land_e`, its skip made a
  write by a pass, the ledger unchanged) is an `incLand` step, logged as a
  write, `[]`. It is no whole-primitive own step (`OwnStep`, `TempRun`'s,
  keeps the operations in flight), and `TempRun`'s log of a retain at the
  count found would record a skip that the ledger does not have
  (`count_log_e`). It does not show the freeze between the test and the
  add; the race below does.
- **The race, sequenced** (`run_race`, `seq_race`, `race_start`,
  `race_freeze`, `race_ledger`, `race_contrast`): from no record in
  flight (`race_start`), thread 1's test, another thread's `OtherStepT`
  (`EnvStepX.pending`, `envC1`), and the call's (`incCheck`), both at
  `LEAN_RC_STICKY + 1`, outside the frozen band; thread 1's
  checked landing, another thread's `OtherStepT` (`EnvStepX.land`),
  moving the box to `LEAN_RC_STICKY`, frozen; the call's landing there
  (`incLand`), its skip made a write by the pass. The log is one write,
  no skip among its entries or in the ledger after it (`i` unchanged),
  while `TempRun`'s entry at the count the landing found records a
  `skippedInc` the ledger lacks. Its views are `Vw`'s, one block per
  object at its extent; no backing is needed (`OtherStepT` asks none).
  Thread 1 reaches the box through a fixed field of the persistent
  constructor at `0x100`, not a reference of its own: its test through
  `OtherStableReach` (`OtherStepT.checkAccess`, `envC1`; a shared ref's
  word is not a fixed slot), its landing through `OtherAccessible`
  (`envT1`).
- **A stale skip at a released count** (`run_f`): the call's failed test
  that read an older frozen count, the box now at
  `LEAN_RC_STICKY_DROP` (`StaleInc.f₀`, `f₂`): an `incStale` step, one
  `skippedInc`, the one the ledger gains. `TempRun`'s log at the count
  found records none (`count_log_f`).
- **Its residue, from `boundary_sign`** (`run_fD`, `seq_fD`,
  `residue_fD`): the box an argument the caller holds (`Q`, `hf`), the
  stale skip, then the call's drop of that temporary at
  `LEAN_RC_STICKY_DROP`, which skips (`TempRunS.dec`, a whole
  `PrimX.decRefLive`), sequenced (`GRunS.Seq`) from a state of the
  discipline (`discA`): `i = d = 1`, the residue empty, the invariant
  the one on the ledger without the pair.
- **Untracked counts** (`run_persistent`, `run_stuck`): a whole-primitive
  retain of a persistent box (count 0) and of an overflow-stuck one
  (`LEAN_RC_STUCK_ST`), which `lean_inc_ref_n` leaves as they are, are
  `incImm` steps logged `noop`, recording nothing.
- **No writer of the call's** (`start_rejected`, `fill_start_call`,
  `fill_rejected`): a valid fill start of a temporary into an empty array
  (`OP3Writers.own_startA`) is an own step attributing the call the
  writer, and the same transition is no own step attributing it none
  (`cw = ⊥`), so no `TempRunS` step; an own step at `cw = ⊥` starts no
  writer at all.
- **Where the stuck scenario is excluded** (`cross_rejected`,
  `cross_stuck`): a checked landing whose pass would take the count to
  `LEAN_RC_STUCK_ST` or below has no step: the pass's guard
  (`IncAdjust.pass`), whose faithfulness to the runtime is the headroom
  premise (`IncAdjust.guard_of_headroom`). The fixture (`gX`) is a state
  of the global invariant (`inv_gX`), the box frozen one above
  `LEAN_RC_STUCK_ST` with its bytes and correction, and the call's record
  in flight; the same state at `LEAN_RC_STICKY` lands (`run_e`).
-/

namespace LeanObjectModelTests.TempRunS

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw apart_Vw setRc_Vw gx gx_extent lw)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.StaleInc (S SD pInc e₀ e₂ f₀ f₁ f₂ inv_e₀ inv_f₀ envSkip_prim skip_f held_inc LS
  ledgerWF_LS)
open LeanObjectModelTests.CheckedLand (u₀ u₂ land_u land_e)

private abbrev A : AddrProfile := .aarch64_va48

/-- A state with the call holding `m`. -/
def r (g : GState) (m : Nat → Nat) : RunState := ⟨g, m, fun _ => False, fun _ => False, none⟩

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
    (GState.callIdle_nil rfl) rfl rfl

theorem own_land_u : OwnStepS A [] Q Q 0 (fun _ => False) hf (fun _ => 0) pInc (r u₀ m₀) (r u₂ m₁) :=
  .land land_u rfl rfl (access u₀) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- **The split retain as a labelled run**: the test, then the landing,
one written retain logged. -/
theorem run_u : TempRunS A [] Q Q Q 0 hf 0x40 (r uP m₀) [] 0 false
    [⟨true, fun _ => 0, fun _ => 0, r u₀ m₀⟩, ⟨true, fun _ => 0, pInc, r u₂ m₁⟩] [.inc false] [] 1 false
    (r u₂ m₁) :=
  .incLand (.incCheck .done own_check_u check_u rfl) own_land_u land_u (fun _ => rfl) pInc_single

theorem run_u_skips : tempEvSkips 0x40 [.inc false] = [] := rfl

/-! ## A landing at a frozen count, landing only -/

/-- **The landing at a frozen count, as a labelled run** (landing only:
the state is frozen before it, the call's record already in flight, so
the freeze between test and add is not shown here; `run_race` shows it):
from the open retain, one `incLand` step, logged as a write. -/
theorem run_e : TempRunS A [] Q Q Q 0 hf 0x40 (r e₀ m₀) [] 0 true
    [⟨true, fun _ => 0, pInc, r e₂ m₁⟩] [.inc false] [] 1 false (r e₂ m₁) :=
  .incLand .done (.land land_e rfl rfl (access e₀) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl) land_e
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

/-! ## The race, sequenced: the call's test, another thread's freeze, the call's landing -/

section Race

/-- A persistent constructor (count 0) at `0x100` whose one field is the
box: the other threads' path to the box through a fixed slot
(`ObjBody.fixed` keeps a constructor's fields; a shared ref's word is not
fixed). -/
def gc : Obj := (⟨0, 16, 1, 0⟩, .ctor [0x40] [])

theorem gc_extent : gc.extent = 16 := by decide

/-- The race's heaps: the box and the constructor, nothing else. -/
theorem Vw_eq {rc : Int} {c : Nat} {o : Obj} (h : (Vw rc gc).heap c = some o) :
    (c = 0x40 ∧ o = RelySteps.box rc) ∨ (c = 0x100 ∧ o = gc) := by
  simp only [Vw, lw, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

/-- **The start of the race**: the box at `LEAN_RC_STICKY + 1` (outside
the frozen band), the call holding its one reference, no record in
flight. -/
def Rm : GState :=
  ⟨Vw (S + 1) gc, rdR (S + 1), heldOf [(0x40, 1)], LS (S + 1), [], [], [], [], [], []⟩

/-- **No record is in flight at the start**: both tests are steps of the
run (`run_race`). -/
theorem race_start : Rm.pend = [] := rfl

/-- After thread 1's passed test: its record in flight. -/
def R0 : GState := { Rm with pend := [.staleCheck 1 0x40] }

/-- After the call's test: its record and thread 1's in flight. -/
def R1 : GState := { R0 with pend := .staleCheck 0 0x40 :: R0.pend }

/-- Thread 1's increment as modelled at the current count: a write, to
`LEAN_RC_STICKY`, both records still in flight. -/
def R1a : GState :=
  ⟨Vw S gc, setRcBytes (rdR (S + 1)) S, heldOf [(0x40, 2)], LS (S + 1), [], [], [], [], [], R1.pend⟩

/-- After thread 1's landing: the box frozen at `LEAN_RC_STICKY`, thread
1's record retired, the call's in flight. -/
def R2 : GState := { R1a with pend := R1.pend.erase (.staleCheck 1 0x40) }

/-- The call's increment as modelled at the frozen count: a skip. -/
def R2a : GState :=
  ⟨Vw S gc, setRcBytes R2.rd S, heldOf [(0x40, 3)], R2.L ++ [.skippedInc 0x40], [], [], [], [], [],
    R2.pend⟩

/-- After the call's landing: the skip made a write by the pass, the count
`LEAN_RC_STICKY - 1`, no skip in the ledger, no record in flight. -/
def R3 : GState :=
  ⟨Vw (S - 1) gc, setRcBytes R2a.rd (S - 1), heldOf [(0x40, 3)], R2.L, [], [], [], [], [], []⟩

/-- Thread 1's passed test of the box, at the unfrozen count. -/
theorem checkT1 : PendStepX A (fun _ => 0) (fun _ => 0) Rm R0 :=
  .staleCheck (t := 1) (o := RelySteps.box (S + 1)) (by decide) List.not_mem_nil List.not_mem_nil rfl
    (countWord_Vw _ _ gc_extent (by unfold RcRange; decide)) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem checkR : PendStepX A (fun _ => 0) (fun _ => 0) R0 R1 :=
  .staleCheck (t := 0) (o := RelySteps.box (S + 1)) (by decide) (by decide) List.not_mem_nil rfl
    (countWord_Vw _ _ gc_extent (by unfold RcRange; decide)) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem held_inc2 (q : Nat) :
    heldOf [(0x40, 3)] q = heldOf [(0x40, 2)] q + pInc q - (fun _ => 0) q := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, pInc, e, beq_false_of_ne e]

theorem inv_R1a : R1a.Inv :=
  ⟨globalCount_of_check (l := lw S gc) (hl := [(0x40, 2)]) (L := LS (S + 1)) (by decide),
    fun _ h => by cases h⟩

theorem inv_R2a : R2a.Inv :=
  ⟨globalCount_of_check (l := lw S gc) (hl := [(0x40, 3)]) (L := R2a.L) (by decide),
    fun _ h => by cases h⟩

theorem incR1 : IncRefN 0x40 1 R1.V R1.rd (.ok (R1a.V, R1a.rd)) :=
  ⟨RelySteps.box (S + 1), rfl, by
      show Vw S gc = { Vw (S + 1) gc with
        heap := (Vw (S + 1) gc).heap.setRc 0x40 (incRefN (RelySteps.box (S + 1)).1.rc 1) }
      rw [show incRefN (RelySteps.box (S + 1)).1.rc 1 = S by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

/-- Thread 1's increment, modelled at the unfrozen count: a write. -/
theorem primT1 : EnvPrim A (fun _ => 0) pInc R1 R1a := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) R1 R1a.V R1a.rd
      (R1.L ++ List.replicate (incSkipped (RelySteps.box (S + 1)).1.rc 1) (.skippedInc 0x40)) :=
    .incRefN (o := RelySteps.box (S + 1)) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gc_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gc_extent) (by decide) incR1
  rw [show R1.L ++ List.replicate (incSkipped (RelySteps.box (S + 1)).1.rc 1) (InFlight.skippedInc 0x40) =
    R1a.L by decide] at hp
  exact ⟨hp, funext held_inc, rfl, inv_R1a, rfl, rfl, rfl, rfl, rfl⟩

/-- **Thread 1's checked add landing** (`CheckedLand`): the count written
from `LEAN_RC_STICKY + 1` to `LEAN_RC_STICKY`, into the frozen band, its
record retired. -/
theorem landT1 : CheckedLand A 1 0x40 1 R1 R2 :=
  ⟨by decide, Nat.le_refl _, by decide, ⟨_, rfl, by decide, by decide⟩, R1a,
    ⟨R1a, primT1, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, rfl, rfl⟩

theorem incR2 : IncRefN 0x40 1 R2.V R2.rd (.ok (R2a.V, R2a.rd)) :=
  ⟨RelySteps.box S, rfl, by
      show Vw S gc = { Vw S gc with heap := (Vw S gc).heap.setRc 0x40 (incRefN (RelySteps.box S).1.rc 1) }
      rw [show incRefN (RelySteps.box S).1.rc 1 = S by decide, setRc_Vw],
    setRcBytes_writes _ _, by
      show BytesAt _ 0x40 (rcBytes (incRefN (RelySteps.box S).1.rc 1))
      rw [show incRefN (RelySteps.box S).1.rc 1 = S by decide]; exact setRcBytes_at _ _⟩

/-- The call's increment, modelled at the frozen count: a skip. -/
theorem primR2 : EnvPrim A (fun _ => 0) pInc R2 R2a := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) R2 R2a.V R2a.rd
      (R2.L ++ List.replicate (incSkipped (RelySteps.box S).1.rc 1) (.skippedInc 0x40)) :=
    .incRefN (o := RelySteps.box S) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw (rd := rdR (S + 1)) _ _ gc_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gc_extent) (by decide) incR2
  rw [show R2.L ++ List.replicate (incSkipped (RelySteps.box S).1.rc 1) (InFlight.skippedInc 0x40) =
    R2a.L by decide] at hp
  exact ⟨hp, funext held_inc2, rfl, inv_R2a, rfl, rfl, rfl, rfl, rfl⟩

/-- The call's stale pass: the skip made the write `LEAN_RC_STICKY - 1`,
landing its record. -/
theorem passR : IncAdjust A R2.V.heap R2.L R2.pendRel R2.D (fun _ c => PendingOp.staleCheck 0 c)
    R2.pend R2a.V R2a.rd R2a.L R2a.pend R3.V R3.rd R3.L R3.pend :=
  .pass (o := RelySteps.box S) (t := 0) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gc_extent (by unfold RcRange; decide)) (apart_Vw _ _ gc_extent) (by decide)
    (by decide)
    ⟨RelySteps.box S, rfl, by
        show Vw (S - 1) gc = { Vw S gc with heap := (Vw S gc).heap.setRc 0x40 ((RelySteps.box S).1.rc - 1) }
        rw [show (RelySteps.box S).1.rc - 1 = S - 1 from rfl, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (by decide) ⟨RelySteps.box S, rfl, by decide⟩

/-- **The call's checked add landing at the count frozen since its test**. -/
theorem landR : CheckedLand A 0 0x40 1 R2 R3 :=
  ⟨by decide, Nat.le_refl _, by decide, ⟨_, rfl, by decide, by decide⟩, R3,
    ⟨R2a, primR2, .tail .refl passR, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (by decide), rfl, rfl⟩

theorem heap_none {rc : Int} {x : Nat} (h1 : x ≠ 0x40) (h2 : x ≠ 0x100) : (Vw rc gc).heap x = none := by
  cases e : (Vw rc gc).heap x with
  | none => rfl
  | some o => rcases Vw_eq e with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> contradiction

theorem not_unshared {rc : Int} (hrc : rc < 0) (h : Layout.rcStuckSt < rc) {x : Nat} {o : Obj}
    (ho : (Vw rc gc).heap x = some o) : isUnshared o.1.rc = false := by
  rcases Vw_eq ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · have h1 : ¬ (0 < rc) := by omega
    have h2 : ¬ (rc ≤ Layout.rcStuckSt) := by omega
    simp [isUnshared, RelySteps.box, h1, h2]
  · decide

/-- **Thread 1's test as another thread's step** (`OtherStepT`, its step
`EnvStepX.pending`, `PendStepX.staleCheck`): it changes nothing but the
records, opening its own. The box's one held reference is the call's
(`m₀`), so thread 1 reaches the box through the persistent constructor at
`0x100`, a root of `OtherStableReach` (count 0, off the deletion list),
whose field is fixed (`OtherStepT.checkAccess`). -/
theorem envC1 {cw : Nat → Prop} :
    OtherStepT A [] Q Q 0 cw hf (fun _ => 0) (fun _ => 0) (r Rm m₀) (r R0 m₀) where
  step := .pending checkT1 fun x w b l h => (h (by simp [r, R0, Rm])).elim
  callWin := rfl
  callWinRec _ h := by simp [r] at h
  noCallLoan := fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [r, R0, Rm]) | _ => simp [PendingOp.callLent] at hl
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    show 0 + m₀ q + 0 ≤ heldOf [(0x40, 1)] q; simp [m₀]
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : (r R0 m₀).g.pendHeld q = 0 := by simp [GState.pendHeld, r, R0, Rm, PendingOp.parked]
    have h2 : (r R0 m₀).g.winHeld q = 0 := by simp [GState.winHeld, r, R0, Rm, PendingOp.winParked]
    have h3 : (r Rm m₀).g.L.count (.incPending q) = 0 := by simp [r, Rm, LS]
    rw [h1, h2, h3]
    have e : (r Rm m₀).mine q = (r Rm m₀).g.held q := rfl
    simp only [hf, Nat.zero_add, Nat.add_zero, e]
    exact Nat.le_add_right _ _
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    change (r Rm m₀).g.V.heap x = some o' at hx
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ hne := absurd hne (GState.not_changed rfl rfl x)
  visibleGain x o o' y ho ho' hlt _ _ := by
    change (r Rm m₀).g.V.heap x = some o' at ho'
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, r, Rm] at hw
  callMarks := rfl
  pend_eq := .inr (.inl (.inl checkT1))
  pendFrame := GState.PendKept.of_nil rfl
  callChecks a := by simp [r, R0, Rm]
  callWriters w _ := by simp [r, R0, Rm]
  checkAccess t' a h := by
    by_cases e : t' = 1 ∧ a = 0x40
    · obtain ⟨rfl, rfl⟩ := e
      exact .inl (.edge (y := 0x100) (o := (gc.1, if isUnshared gc.1.rc then gc.2 else gc.2.fixed))
        (.root (.inr ⟨⟨gc, rfl, rfl⟩, List.not_mem_nil⟩))
        (LeanHeap.fixed_eq_some (rfl : (r Rm m₀).g.V.heap 0x100 = some gc)) (by decide) trivial)
    · exfalso
      have hb : (PendingOp.staleCheck 1 0x40 == PendingOp.staleCheck t' a) = false :=
        beq_false_of_ne fun h' => by cases h'; exact e ⟨rfl, rfl⟩
      simp [r, R0, Rm, List.count_cons, hb] at h

/-- **Thread 1's landing as another thread's step** (`OtherStepT`, its
step `EnvStepX.land`): it changes the state, moving the box into the
frozen band, and leaves the call's records as they are. Thread 1 holds no
reference of its own to the box before it (the one held reference is the
call's, `m₀`): its access (`OtherStepT.access`) is through the persistent
constructor at `0x100`, a root of `OtherAccessible` (count 0), whose field
reaches the box, as its test's was (`envC1`). The reference its landing
produces is its own. -/
theorem envT1 {cw : Nat → Prop} :
    OtherStepT A [] Q Q 0 cw hf (fun _ => 0) pInc (r R1 m₀) (r R2 m₀) where
  step := .land landT1
  callWin := rfl
  callWinRec _ h := by simp [r] at h
  noCallLoan := fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [r, R1, R2]) | _ => simp [PendingOp.callLent] at hl
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    show 0 + m₀ q + 0 ≤ heldOf [(0x40, 1)] q; simp [m₀]
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : (r R2 m₀).g.pendHeld q = 0 := by
      simp [GState.pendHeld, r, R2, R1, R0, R1a, PendingOp.parked]
    have h2 : (r R2 m₀).g.winHeld q = 0 := by
      simp [GState.winHeld, r, R2, R1, R0, R1a, PendingOp.winParked]
    have h3 : (r R1 m₀).g.L.count (.incPending q) = 0 := by simp [r, R1, R0, Rm, LS]
    rw [h1, h2, h3]
    have e : (r R1 m₀).mine q = (r R1 m₀).g.held q := rfl
    simp only [hf, Nat.zero_add, Nat.add_zero, e]
    exact Nat.le_add_right _ _
  mine_eq := rfl
  access x _ := by
    by_cases e : x = 0x40
    · subst e
      exact .inr (.inl (.edge (y := 0x100) (o := gc) (.root (.inr ⟨⟨gc, rfl, rfl⟩, List.not_mem_nil⟩)) rfl
        (by decide) trivial))
    · by_cases e' : x = 0x100
      · subst e'; exact .inr (.inl (.root (.inr ⟨⟨gc, rfl, rfl⟩, List.not_mem_nil⟩)))
      · exact .inl (heap_none e e')
  stores x o' y hx hlt := by
    change (Vw S gc).heap x = some o' at hx
    rcases Vw_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (Nat.lt_irrefl _)
  notHeld x o ho hun _ := by
    rw [not_unshared (rc := S + 1) (by decide) (by decide) ho] at hun; cases hun
  visibleGain x o o' y ho _ _ hun _ := by
    rw [not_unshared (rc := S + 1) (by decide) (by decide) ho] at hun; cases hun
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, r, R1, R0, Rm, PendingOp.writer?] at hw
  callMarks := rfl
  pend_eq := .inr (.inr ⟨1, 0x40, 1, landT1⟩)
  pendFrame op hop y hy := by
    have : op.keptAt (r R2 m₀).g = [] := by
      simp only [r, R1, R0, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl <;> rfl
    rw [this] at hy; cases hy
  callChecks a := by simp [r, R2, R1, R1a, R0, List.count_cons]
  callWriters w _ := by simp [r, R2, R1, R1a, R0]
  checkAccess _ _ h := absurd h (Nat.not_lt.mpr (List.erase_sublist.count_le _))

theorem own_checkR {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Q Q 0 cw hf (fun _ => 0) (fun _ => 0) (r R0 m₀) (r R1 m₀) :=
  .check checkR rfl (.inl ⟨fun _ hw _ => by simp [GState.writers, r, R0, Rm, PendingOp.writer?] at hw,
    .root (.inl (by simp [r, m₀, heldOf]))⟩) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem own_landR {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Q Q 0 cw hf (fun _ => 0) pInc (r R2 m₀) (r R3 m₁) :=
  .land landR rfl rfl (access R2) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- **The race as a labelled run**, from no record in flight
(`race_start`): thread 1's test and the call's at `LEAN_RC_STICKY + 1`,
thread 1's landing freezing the box, the call's landing at the frozen
count, logged as a write. -/
theorem run_race : TempRunS A [] Q Q Q 0 hf 0x40 (r Rm m₀) [] 0 false
    [⟨false, fun _ => 0, fun _ => 0, r R0 m₀⟩, ⟨true, fun _ => 0, fun _ => 0, r R1 m₀⟩,
      ⟨false, fun _ => 0, pInc, r R2 m₀⟩, ⟨true, fun _ => 0, pInc, r R3 m₁⟩] [.inc false] [] 1 false (r R3 m₁) :=
  .incLand (.env (.incCheck (.env .done ⟨fun _ => False, envC1⟩) own_checkR checkR rfl) ⟨fun _ => False, envT1⟩) own_landR landR
    (fun _ => rfl) pInc_single

/-- **Its sequencing witness**: thread 1's test first, its landing between
the call's test and the call's landing, the call's record kept by it and
retired by the call's landing. -/
theorem seq_race : GRunS.Seq A [] Q Q Q 0 hf [] (r Rm m₀)
    [⟨false, fun _ => 0, fun _ => 0, r R0 m₀⟩, ⟨true, fun _ => 0, fun _ => 0, r R1 m₀⟩,
      ⟨false, fun _ => 0, pInc, r R2 m₀⟩, ⟨true, fun _ => 0, pInc, r R3 m₁⟩] :=
  .env envC1
    (.own own_checkR (fun _ h => absurd h (by simp [r, R0, Rm]))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, r, R0, Rm, PendingOp.writer?] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, r, R0, Rm, PendingOp.writer?] at hw)
      (.env envT1
        (.own own_landR (fun _ h => by simpa [r, R3] using h)
          (fun ⟨_, hw, _⟩ => by simp [GState.writers, r, R2, R1, R1a, R0, PendingOp.writer?] at hw)
          (fun ⟨_, hw, _⟩ => by simp [GState.writers, r, R2, R1, R1a, R0, PendingOp.writer?] at hw)
          (.done _ _))))

/-- **The freeze**: both tests were at an unfrozen count; thread 1's
landing changed the state, leaving the box frozen at the call's landing. -/
theorem race_freeze : isUnstuckMt (RelySteps.box (S + 1)).1.rc = true ∧
    R1.V.heap 0x40 = some (RelySteps.box (S + 1)) ∧ R2.V.heap 0x40 = some (RelySteps.box S) ∧
    isUnstuckMt (RelySteps.box S).1.rc = false ∧ R2.V.heap ≠ R1.V.heap :=
  ⟨by decide, rfl, rfl, by decide, fun e => by
    have := congrFun e 0x40
    simp only [show R2.V.heap 0x40 = some (RelySteps.box S) from rfl,
      show R1.V.heap 0x40 = some (RelySteps.box (S + 1)) from rfl, Option.some.injEq] at this
    exact absurd (congrArg (fun o : Obj => o.1.rc) this) (by decide)⟩

/-- **The split model's accounting**: the landing logged a write, no skip
among its entries (`i` unchanged), none in the ledger after it. -/
theorem race_ledger : tempEvSkips 0x40 [.inc false] = [] ∧ R3.L.count (.skippedInc 0x40) = 0 := by
  decide

/-- **`TempRun`'s log at the count found would differ**: a retain logged at
the frozen count `LEAN_RC_STICKY` its landing found records a
`skippedInc`, which the ledger after the landing does not have. -/
theorem race_contrast : tempEntry 0x40 (RelySteps.box S).1.rc true = [.skippedInc 0x40] ∧
    (.skippedInc 0x40 : InFlight) ∉ R3.L := by
  decide

end Race

/-! ## A stale skip at a released count -/

theorem stale_f : StaleSkip A 0x40 1 f₀ f₂ :=
  ⟨Nat.le_refl _, f₁, envSkip_prim, .tail .refl skip_f, rfl, rfl, rfl, rfl, rfl, rfl, by
    simp [f₀, f₂, show incSkipped (RelySteps.box SD).1.rc 1 = 0 by decide]⟩

/-- **The stale skip as a labelled run**: one `incStale` step, one
`skippedInc`, the one the ledger gains. -/
theorem run_f : TempRunS A [] Q Q Q 0 hf 0x40 (r f₀ m₀) [] 0 false
    [⟨true, fun _ => 0, pInc, r f₂ m₁⟩] [.inc true] [] 1 false (r f₂ m₁) :=
  .incStale .done (.staleSkip stale_f rfl rfl (access f₀) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl) stale_f
    (fun _ => rfl) pInc_single

theorem run_f_ledger :
    tempEvSkips 0x40 [.inc true] = [.skippedInc 0x40] ∧ f₂.L = f₀.L ++ [.skippedInc 0x40] :=
  ⟨rfl, stale_f.facts.2.2.2.2.2.2.2.1⟩

/-- `TempRun`'s log of the retain at the count found, unfrozen, records
none. -/
theorem count_log_f : tempEntry 0x40 (RelySteps.box SD).1.rc true = [] := by decide

/-! ## The residue, sequenced, from `boundary_sign` -/

/-- The box, the argument the caller holds. -/
abbrev Qa : Nat → Prop := (· = 0x40)

/-- The caller's reference to the box. -/
def hfa : Nat → Nat := heldOf [(0x40, 1)]

/-- The call holding nothing of its own. -/
def mz : Nat → Nat := fun _ => 0

theorem accessA (g : GState) (m : Nat → Nat) : CallAccessible hfa (r g m) 0x40 :=
  .root (.inl (by simp [hfa, heldOf]))

theorem own_staleA {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Qa Qa 0 cw hfa (fun _ => 0) pInc (r f₀ mz) (r f₂ pInc) :=
  .staleSkip stale_f rfl rfl (accessA f₀ mz) (funext fun q => by simp [r, mz]) rfl rfl
    (GState.callIdle_nil rfl) rfl rfl

/-- After the call's drop of its temporary at `LEAN_RC_STICKY_DROP`: the
count as it was, one `skippedDrop` recorded. -/
def fD : GState :=
  ⟨Vw SD gx, setRcBytes f₂.rd SD, heldOf [(0x40, 1)], f₂.L ++ [.skippedDrop 0x40], [], [], [], [], [], []⟩

theorem decD : DecRefLive 0x40 f₂.V f₂.rd (.ok (fD.V, fD.rd)) :=
  ⟨RelySteps.box SD, SD, rfl, by decide, RelySteps.box SD, rfl, by
      show Vw SD gx = { Vw SD gx with heap := (Vw SD gx).heap.setRc 0x40 SD }
      rw [setRc_Vw],
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem inv_fD : fD.Inv :=
  ⟨globalCount_of_check (l := lw SD gx) (hl := [(0x40, 1)]) (L := fD.L) (by decide), fun _ h => by cases h⟩

theorem entry_SD : tempEntry 0x40 (RelySteps.box SD).1.rc false = [.skippedDrop 0x40] := by decide

theorem prim_dropD : EnvPrimX A (single 0x40) (fun _ => 0) f₂ fD := by
  have hp := PrimX.decRefLive (A := A) (s := f₂) (a := 0x40) (o := RelySteps.box SD)
    (by show 1 ≤ heldOf [(0x40, 2)] 0x40; decide) rfl
    (show decRef (RelySteps.box SD).1.rc = some SD by decide)
    (countWord_Vw (rd := setRcBytes (rdR SD) (SD - 1)) SD gx gx_extent (by unfold RcRange; decide)) decD
  have hL : (f₂.L ++ if (rawCount (RelySteps.box SD).1.rc).isSome ∧ SD = (RelySteps.box SD).1.rc then
      [InFlight.skippedDrop 0x40] else []) = fD.L := by
    rw [show (if (rawCount (RelySteps.box SD).1.rc).isSome ∧ SD = (RelySteps.box SD).1.rc then
      [InFlight.skippedDrop 0x40] else []) = [InFlight.skippedDrop 0x40] by decide]
    rfl
  rw [hL] at hp
  refine ⟨hp, ?_, rfl, inv_fD, rfl, rfl, rfl, rfl, rfl⟩
  funext q
  show heldOf [(0x40, 1)] q = heldOf [(0x40, 2)] q + 0 - single 0x40 q
  by_cases h : q = 0x40
  · subst h; decide
  · simp [heldOf, List.lookup, single, h, beq_false_of_ne h]

theorem own_dropA {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Qa Qa 0 cw hfa (single 0x40) (fun _ => 0) (r f₂ pInc) (r fD mz) :=
  .prim prim_dropD (fun _ _ _ _ _ => rfl) (fun q => Nat.le_of_eq (pInc_single q).symm)
    (funext fun q => by show 0 = pInc q + 0 - single 0x40 q; rw [pInc_single]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact (h rfl).elim
      · exact absurd h (Nat.lt_irrefl 0))
    rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- **The stale skip, then the call's drop of that temporary**, as a
labelled run: a skip, then a drop at `LEAN_RC_STICKY_DROP`, which skips. -/
theorem run_fD : TempRunS A [] Qa Qa (fun _ => False) 0 hfa 0x40 (r f₀ mz) [] 0 false
    [⟨true, fun _ => 0, pInc, r f₂ pInc⟩, ⟨true, single 0x40, fun _ => 0, r fD mz⟩] [.inc true, .dec SD]
    [] 0 false (r fD mz) :=
  .dec (o := RelySteps.box SD) (.incStale .done own_staleA stale_f (fun _ => rfl) pInc_single) own_dropA
    (fun _ => rfl) (fun _ => rfl) rfl ⟨SD, by decide, (setRc_Vw SD SD gx).symm⟩
    (by rw [entry_SD]; rfl)

/-- **Its sequencing witness**: no record of the call's and no writer in
flight at either step. -/
theorem seq_fD : GRunS.Seq A [] Qa Qa (fun _ => False) 0 hfa [] (r f₀ mz)
    [⟨true, fun _ => 0, pInc, r f₂ pInc⟩, ⟨true, single 0x40, fun _ => 0, r fD mz⟩] :=
  .own own_staleA (fun _ h => absurd h (by simp [r, f₀]))
    (fun ⟨_, hw, _⟩ => by simp [r, f₀, GState.writers] at hw)
    (fun ⟨_, hw, _⟩ => by simp [r, f₀, GState.writers] at hw)
    (.own own_dropA (fun _ h => absurd h (by simp [r, f₂]))
      (fun ⟨_, hw, _⟩ => by simp [r, f₂, GState.writers] at hw)
      (fun ⟨_, hw, _⟩ => by simp [r, f₂, GState.writers] at hw) (.done _ _))

theorem leA (q : Nat) : (r f₀ mz).mine q + hfa q ≤ (r f₀ mz).g.held q := by
  simp [r, mz, hfa, f₀]

/-- The start, a state of the discipline: the box protected, multi-threaded
at `LEAN_RC_STICKY_DROP`, retained through the caller's reference. -/
theorem discA : Discipline Qa hfa (r f₀ mz) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv_f₀
  markHeld_le := RunState.markHeld_le_of_nil rfl leA
  committed := RunState.committed_of_nil rfl leA
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := ledgerWF_LS f₀ SD (by decide) 0x40 (by decide) fun _ _ h => absurd h (by decide)
  sharedClosed := GState.sharedClosed_of_ofList (lw SD gx)
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a _ ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by
    subst ha
    rw [show (r f₀ mz).g.V.heap 0x40 = some (RelySteps.box SD) from rfl] at ho
    cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [r, f₀, LS])
  pendingEdge := .of_nil (by simp [r, f₀]) fun _ _ => by simp [r, f₀, LS]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem tw_fD : TempWord ([TempEv.inc true, .dec SD].map TempEv.kind) := fun k => by
  show 0 ≤ tempExcess ([true, false].take k) ∧ tempExcess ([true, false].take k) ≤ tempDepth
  rcases k with _ | _ | _ | k <;> simp [tempExcess, tempDepth] <;> decide

theorem skips_fD : tempEvSkips 0x40 [.inc true, .dec SD] = [.skippedInc 0x40, .skippedDrop 0x40] := by
  decide

/-- **The residue after the stale skip and the drop, from
`TempRunS.boundary_sign`**: the skips ordered, `i = d = 1`, the residue
empty: the state's invariant is the one on the ledger without the pair. -/
theorem residue_fD : SkipsOrdered 0x40 ([TempEv.inc true, .dec SD].map TempEv.toLog) ∧
    ∃ L₀, fD.L.Perm (L₀ ++ [.skippedInc 0x40, .skippedDrop 0x40]) ∧
      (fD.Inv ↔ GlobalInv fD.V fD.held L₀ fD.D) := by
  obtain ⟨hSO, -, L₀, hP, hI⟩ := run_fD.boundary_sign seq_fD discA rfl tw_fD (by decide)
  obtain ⟨hI, -⟩ := hI
  rw [skips_fD] at hP hI
  have hc : [InFlight.skippedInc 0x40, .skippedDrop 0x40].count (.skippedDrop 0x40) -
      [InFlight.skippedInc 0x40, .skippedDrop 0x40].count (.skippedInc 0x40) = 0 := by decide
  rw [hc, List.replicate_zero, List.append_nil] at hI
  exact ⟨hSO, L₀, hP, hI⟩

/-! ## Untracked counts: a `noop` -/

/-- The box at an untracked count `rc`, the call holding one reference. -/
def gN (rc : Int) : GState := ⟨Vw rc gx, rdR rc, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩

/-- After the call's whole-primitive retain: the count as it was. -/
def gN' (rc : Int) : GState :=
  ⟨Vw rc gx, setRcBytes (rdR rc) rc, heldOf [(0x40, 2)], List.replicate (incSkipped rc 1) (.skippedInc 0x40),
    [], [], [], [], [], []⟩

theorem incN (rc : Int) (h : incRefN rc 1 = rc) :
    IncRefN 0x40 1 (gN rc).V (gN rc).rd (.ok ((gN' rc).V, (gN' rc).rd)) :=
  ⟨RelySteps.box rc, rfl, by
      show Vw rc gx = { Vw rc gx with heap := (Vw rc gx).heap.setRc 0x40 (incRefN rc 1) }
      rw [h, setRc_Vw],
    setRcBytes_writes _ _, by show BytesAt _ 0x40 (rcBytes (incRefN rc 1)); rw [h]; exact setRcBytes_at _ _⟩

theorem primN (rc : Int) (h : incRefN rc 1 = rc) (hR : RcRange rc) (hz : ¬ (Layout.rcSticky < rc ∧ rc < 0))
    (hinv : (gN' rc).Inv) : EnvPrimX A (fun _ => 0) pInc (gN rc) (gN' rc) :=
  ⟨.incRefN (o := RelySteps.box rc) List.not_mem_nil rfl hR (countWord_Vw _ _ gx_extent hR)
      (fun _ _ _ => apart_Vw _ _ gx_extent) (by decide) (.inr hz) (incN rc h),
    funext held_inc, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

theorem own_N (rc : Int) (h : incRefN rc 1 = rc) (hR : RcRange rc) (hz : ¬ (Layout.rcSticky < rc ∧ rc < 0))
    (hinv : (gN' rc).Inv) :
    OwnStepS A [] Q Q 0 (fun _ => False) hf (fun _ => 0) pInc (r (gN rc) m₀) (r (gN' rc) m₁) :=
  .prim (primN rc h hR hz hinv) (fun _ _ h => h.elim) (fun _ => Nat.zero_le _)
    (funext fun q => by simp [r, m₁])
    (fun x hx => by
      by_cases e : x = 0x40
      · subst e; exact .inr (access _)
      · rcases hx with hx | hx
        · exact (hx rfl).elim
        · simp [pInc, e] at hx)
    rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem run_N (rc : Int) (h : incRefN rc 1 = rc) (hR : RcRange rc) (hz : ¬ (Layout.rcSticky < rc ∧ rc < 0))
    (hinv : (gN' rc).Inv) :
    TempRunS A [] Q Q Q 0 hf 0x40 (r (gN rc) m₀) [] 0 false [⟨true, fun _ => 0, pInc, r (gN' rc) m₁⟩]
      [TempEv.ofInc rc] [] 1 false (r (gN' rc) m₁) :=
  .incImm (o := RelySteps.box rc) .done (own_N rc h hR hz hinv) (primN rc h hR hz hinv) (fun _ => rfl)
    pInc_single rfl

theorem inv_N0 : (gN' 0).Inv :=
  ⟨globalCount_of_check (l := lw 0 gx) (hl := [(0x40, 2)]) (L := List.replicate (incSkipped 0 1) (.skippedInc 0x40))
    (by decide), fun _ h => by cases h⟩

theorem inv_NX : (gN' Layout.rcStuckSt).Inv :=
  ⟨globalCount_of_check (l := lw Layout.rcStuckSt gx) (hl := [(0x40, 2)])
    (L := List.replicate (incSkipped Layout.rcStuckSt 1) (.skippedInc 0x40)) (by decide), fun _ h => by cases h⟩

/-- **A retain of a persistent box**: an `incImm` step logged `noop`. -/
theorem run_persistent : TempRunS A [] Q Q Q 0 hf 0x40 (r (gN 0) m₀) [] 0 false
    [⟨true, fun _ => 0, pInc, r (gN' 0) m₁⟩] [.noop] [] 1 false (r (gN' 0) m₁) := by
  have := run_N 0 (by decide) (by unfold RcRange; decide) (by decide) inv_N0
  rwa [show TempEv.ofInc 0 = .noop by decide] at this

/-- **A retain of an overflow-stuck box** (`LEAN_RC_STUCK_ST`): an
`incImm` step logged `noop`. -/
theorem run_stuck : TempRunS A [] Q Q Q 0 hf 0x40 (r (gN Layout.rcStuckSt) m₀) [] 0 false
    [⟨true, fun _ => 0, pInc, r (gN' Layout.rcStuckSt) m₁⟩] [.noop] [] 1 false
    (r (gN' Layout.rcStuckSt) m₁) := by
  have := run_N Layout.rcStuckSt (by decide) (by unfold RcRange; decide) (by decide) inv_NX
  rwa [show TempEv.ofInc Layout.rcStuckSt = .noop by decide] at this

/-- A `noop` records nothing, and the adapter accounts it as a write. -/
theorem noop_skips : tempEvSkips 0x40 [.noop] = [] ∧ TempEv.noop.toLog = (TempEv.inc false).toLog :=
  ⟨rfl, (TempEv.toLog_noop 0x40).2.2⟩

/-! ## No writer of the call's -/

/-- **An own step attributing the call no writer starts none**
(`OwnStepS.nil_noStart`): so no `TempRunS` step parks a temporary or a
holder in a writer of the call's. -/
theorem start_rejected {Ψ : RetPolicy} {Q₀ Q' : Nat → Prop} {t : Nat} {hf' c p : Nat → Nat}
    {s s' : RunState} (hinv : s.g.Inv) {w : EdgeWriter} (hw : w ∈ s'.g.writers)
    (hn : w.dst ∉ s.g.writers.map (·.dst)) : ¬ OwnStepS A Ψ Q₀ Q' t (fun _ => False) hf' c p s s' :=
  fun h => hn (h.nil_noStart hinv w hw)

section Fill
open LeanObjectModelTests.OP3Writers (gAS gA0 hA0 rA WA0 lA own_startA)

/-- **A valid fill start of the box, a temporary, into an empty array**
(`OP3Writers.own_startA`): an own step attributing the call the writer. -/
theorem fill_start_call : OwnStepS A [] (fun _ => False) Q 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    ⟨gAS, hA0, fun _ => False, fun _ => False, none⟩ (rA gA0) :=
  own_startA

theorem inv_gAS : gAS.Inv :=
  ⟨globalCount_of_check (l := lA 0) (hl := [(0x40, 1), (0x100, 1)]) (L := []) (by decide),
    fun _ h => by cases h⟩

/-- **The same fill start is no step of the call's at `cw = ⊥`.** -/
theorem fill_rejected :
    ¬ OwnStepS A [] (fun _ => False) Q 1 (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      ⟨gAS, hA0, fun _ => False, fun _ => False, none⟩ (rA gA0) :=
  start_rejected (w := WA0) inv_gAS (by simp [rA, gA0, GState.writers, PendingOp.writer?])
    (by simp [gAS, GState.writers])

end Fill

/-! ## Where the stuck scenario is excluded -/

/-- **A landing whose pass would cross `LEAN_RC_STUCK_ST` has no step**
(`CheckedLand.stuck_lt`): the count after a landing is above it. -/
theorem cross_rejected {t a n : Nat} {g g' : GState} {o : Obj} (ho : g.V.heap a = some o)
    (hc : o.1.rc - n ≤ Layout.rcStuckSt) : ¬ CheckedLand A t a n g g' := fun h => by
  obtain ⟨-, hself, -⟩ := h.facts
  have := h.stuck_lt (hself o ho).1
  simp only at this
  omega

/-- The box frozen one above `LEAN_RC_STUCK_ST`, its bytes and correction
with it (`e₀`'s shape), the call's record of it in flight. -/
def gX : GState :=
  ⟨Vw (Layout.rcStuckSt + 1) gx, rdR (Layout.rcStuckSt + 1), heldOf [(0x40, 1)], LS (Layout.rcStuckSt + 1),
    [], [], [], [], [], [.staleCheck 0 0x40]⟩

/-- It is a state of the global invariant. -/
theorem inv_gX : gX.Inv :=
  ⟨globalCount_of_check (l := lw (Layout.rcStuckSt + 1) gx) (hl := [(0x40, 1)]) (L := LS (Layout.rcStuckSt + 1))
    (by decide), fun _ h => by cases h⟩

/-- **No retain lands on it**: the real-C crossing to a stuck count is no
step of the model. -/
theorem cross_stuck (g' : GState) : ¬ CheckedLand A 0 0x40 1 gX g' :=
  cross_rejected (o := RelySteps.box (Layout.rcStuckSt + 1)) rfl (by decide)

end LeanObjectModelTests.TempRunS
