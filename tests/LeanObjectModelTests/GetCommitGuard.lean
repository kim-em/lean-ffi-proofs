/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModel.GetCommitGuard
import LeanObjectModelTests.GetSplit

/-!
# A get's commit guard from the headroom bound

`GState.checkedGet_guard` (`LeanObjectModel/GetCommitGuard.lean`) derives
`PendStep.getCommit`'s guard `LEAN_RC_STUCK_ST < rc - 1` at a checked get
window from `Headroom`, the global invariant and the well-formed pending
records. One family of runs is tested here, at a box count `R`: a persistent ref
`x` holding the box `w`; the get opens on `x`, checks and commits
(`c₀` to `c₃`). The box's count is reconciled with its references by a
`reset` correction (`RR R`), a synthetic witness standing for the
references a real run would hold near the frozen band, as `GetSplit`'s
`RS` and `RT`.

- **The least count the bound admits** (`Rp`, `LEAN_RC_STUCK_ST` plus
  one maximal increment plus one): the checked state meets the global
  invariant, the records and `Headroom` (`inv_p`, `pendWF_p`,
  `headroom_p`), so the lemma gives the guard (`guard_p`), and the commit
  is a step (`commit_p`).
- **Where the guard goes stale** (`Rn`, `LEAN_RC_STUCK_ST + 1`): a
  fixture for the end of a run in which, after the get's test passed at `LEAN_RC_STICKY + 1`,
  4095 other threads passed a maximal increment's test (`PendStep.begin`)
  before any add, then each landed (`PendStep.commit`), their entries
  spent: the count `4095 * LEAN_RC_INC_MAX` lower, the get's one entry
  left. The fixture is not that run's replay: the run's 4095 checks would
  leave `4095 * LEAN_RC_INC_MAX` more references held, which the fixture
  folds into the synthetic correction `RR Rn`. The global invariant and the
  records hold there (`inv_n`,
  `pendWF_n`, with the get's check taken at that count itself, which
  `getCheck` admits), the runtime's `fetch_sub` would still run, and no
  step takes the window to `incd` (`crowd_no_commit`). `Headroom` fails
  there, at every charge of stale checks (`crowd_not_headroom`): the stale
  case lies outside the premise. `crowd` states the four together, the
  commit excluded from the rely's own steps (`PendStepX`).
-/

namespace LeanObjectModelTests.GetCommitGuard

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.GetWindow (gPHdr)
open LeanObjectModelTests.GetSplit (rdR not_objAt_x gx gx0 lw Vw setRc_Vw set_Vw apart_Vw countWord_Vw
  gx0_extent held_g₁ held_g₂)

private abbrev A : AddrProfile := .aarch64_va48

/-- The box's correction at count `R`: its `-R` against the references the
fixture holds (one, `x`'s slot or the getter's first, beyond the get's
pending one). -/
def RR (R : Int) : InFlight := .reset 0x40 (-R - 1)

def c₀ (R : Int) : GState := ⟨Vw R gx, rdR R, heldOf [], [RR R], [], [], [], [], [], []⟩

def c₁ (R : Int) : GState :=
  ⟨Vw R gx0, rdR R, heldOf [(0x40, 1)], [RR R], [], [], [], [], [],
    [.refGet 0x100 0x40 .open (.persistent [])]⟩

def c₂ (R : Int) : GState :=
  ⟨Vw R gx0, rdR R, heldOf [(0x40, 2)], [RR R, .incPending 0x40], [], [], [], [], [],
    [.refGet 0x100 0x40 .checked (.persistent [])]⟩

def c₃ (R : Int) : GState :=
  ⟨Vw (R - 1) gx0, setRcBytes (rdR R) (R - 1), heldOf [(0x40, 2)], [RR R], [], [], [], [], [],
    [.refGet 0x100 0x40 .incd (.persistent [])]⟩

/-- The opening (`getOpen`), `x` its own lender. -/
theorem open_c (R : Int) :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (c₀ R) (c₁ R) := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inr (.inl ⟨rfl, gx, rfl, rfl⟩), (fun _ h => by cases h),
      List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => by simp [c₀, RR]) ?_ (funext held_g₁)
    rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun h => absurd h (not_objAt_x _ _))
  show Vw R gx0 = { Vw R gx with heap := (Vw R gx).heap.set 0x100 gx0 }
  rw [set_Vw]; rfl

/-- The test passes (`getCheck`) at a shared count `R`. -/
theorem check_c (R : Int) (hR : RcRange R) (h1 : Layout.rcStuckSt < R) (h2 : R < 0) :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (c₁ R) (c₂ R) :=
  .getCheck (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box R)
    (List.mem_singleton_self _) (by decide) List.not_mem_nil rfl (countWord_Vw _ _ gx0_extent hR)
    h1 h2 rfl rfl (funext held_g₂) rfl rfl rfl rfl rfl rfl rfl

theorem pendWF_c (R : Int) (hR : RcRange R) (h1 : Layout.rcStuckSt < R) (h2 : R < 0) :
    (c₂ R).PendingWF := by
  have hw₁ : (c₁ R).PendingWF :=
    (open_c R).pendWF (GState.PendingWF.nil rfl fun _ => by simp [c₀, RR]) fun x v l' h _ => by
      simp only [c₁, c₀, List.cons.injEq, PendingOp.refGet.injEq, and_true] at h
      obtain ⟨rfl, rfl, -, -⟩ := h
      exact ⟨RelySteps.box R, rfl, isUnshared_eq_false_iff.mpr ⟨h1, by simp only [RelySteps.box]; omega⟩⟩
  exact (check_c R hR h1 h2).pendWF hw₁ fun _ _ _ h _ => by simp [c₂, c₁] at h

/-! ## The least count the bound admits -/

/-- `LEAN_RC_STUCK_ST + LEAN_RC_INC_MAX + 1`: with the get's one pending
increment, the count less it is `LEAN_RC_STICKY` less `headroomIncs`
maximal increments, the bound's floor. -/
def Rp : Int := Layout.rcStuckSt + Layout.rcIncMax + 1

theorem Rp_range : RcRange Rp := by unfold RcRange; decide

theorem inv_p : (c₂ Rp).Inv :=
  ⟨globalCount_of_check (l := lw Rp gx0) (hl := [(0x40, 2)]) (L := [RR Rp, .incPending 0x40])
    (by decide), fun _ h => by cases h⟩

theorem pendWF_p : (c₂ Rp).PendingWF := pendWF_c Rp Rp_range (by decide) (by decide)

/-- **`Headroom` at the checked state**, charging no stale check. -/
theorem headroom_p : Headroom (c₂ Rp).V.heap (c₂ Rp).L (c₂ Rp).D (fun _ => 0) := by
  intro a o ho _ hrc _
  by_cases e : a = 0x40
  · subst e
    have : o = RelySteps.box Rp := by simpa [c₂, Vw, lw, LeanHeap.ofList, List.lookup] using ho.symm
    subst this
    refine ⟨by decide, fun _ => by decide⟩
  · by_cases e' : a = 0x100
    · subst e'
      have : o = gx0 := by simpa [c₂, Vw, lw, LeanHeap.ofList, List.lookup] using ho.symm
      subst this
      exact absurd hrc (by decide)
    · have hb1 : (a == 0x40) = false := beq_false_of_ne e
      have hb2 : (a == 0x100) = false := beq_false_of_ne e'
      simp [c₂, Vw, lw, LeanHeap.ofList, List.lookup, hb1, hb2] at ho

/-- **The guard, from the lemma**. -/
theorem guard_p : ¬ IsScalar 0x40 ∧ 0x40 ∉ (c₂ Rp).D ∧
    ∃ o, (c₂ Rp).V.heap 0x40 = some o ∧ Layout.rcStuckSt < o.1.rc - 1 :=
  GState.checkedGet_guard inv_p pendWF_p headroom_p (x := 0x100) (l := .persistent [])
    (List.mem_singleton_self _)

/-- **The commit is a step** (`getCommit`), from `Rp` to `Rp - 1`. -/
theorem commit_p : PendStep A (fun _ => 0) (fun _ => 0) (c₂ Rp) (c₃ Rp) :=
  .getCommit (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box Rp) (L₀ := [RR Rp])
    (List.mem_singleton_self _) (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx0_extent Rp_range) (apart_Vw _ _ gx0_extent)
    ⟨RelySteps.box Rp, rfl, by
        show Vw (Rp - 1) gx0 = { Vw Rp gx0 with heap := (Vw Rp gx0).heap.setRc 0x40 ((RelySteps.box Rp).1.rc - 1) }
        rw [show (RelySteps.box Rp).1.rc - 1 = Rp - 1 from rfl, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (List.Perm.refl _) rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## Where the guard goes stale -/

/-- `LEAN_RC_STUCK_ST + 1`: `LEAN_RC_STICKY + 1` less the 4095 maximal
increments of the other threads that checked and landed. -/
def Rn : Int := Layout.rcStuckSt + 1

theorem Rn_crowd : Rn = Layout.rcSticky + 1 - 4095 * Layout.rcIncMax := by decide

theorem Rn_range : RcRange Rn := by unfold RcRange; decide

theorem inv_n : (c₂ Rn).Inv :=
  ⟨globalCount_of_check (l := lw Rn gx0) (hl := [(0x40, 2)]) (L := [RR Rn, .incPending 0x40])
    (by decide), fun _ h => by cases h⟩

theorem pendWF_n : (c₂ Rn).PendingWF := pendWF_c Rn Rn_range (by decide) (by decide)

/-- **No step commits the get there**: the guard fails, and no `PendStep`
takes the checked window to `incd`. -/
theorem crowd_no_commit (c p : Nat → Nat) (s' : GState)
    (hp : s'.pend = [.refGet 0x100 0x40 .incd (.persistent [])]) : ¬ PendStep A c p (c₂ Rn) s' := by
  intro h
  cases h <;> try simp_all [c₂, Vw, lw, LeanHeap.ofList, List.lookup, RelySteps.box, Rn]
  all_goals
    subst_vars
    simp_all

/-- **`Headroom` fails there**, whatever the stale checks charged: the
count less the get's pending increment is `LEAN_RC_STUCK_ST`, below the
bound's floor `LEAN_RC_STUCK_ST + LEAN_RC_INC_MAX`. -/
theorem crowd_not_headroom (S : Nat → Nat) : ¬ Headroom (c₂ Rn).V.heap (c₂ Rn).L (c₂ Rn).D S := by
  intro h
  have h1 := (h 0x40 (RelySteps.box Rn) rfl List.not_mem_nil (by decide) (by decide)).1
  have hc : (c₂ Rn).L.count (.incPending 0x40) = 1 := by decide
  rw [hc] at h1
  simp only [RelySteps.box, Rn, Layout.rcSticky, Layout.rcStuckSt, Layout.intMin, headroomIncs,
    Layout.rcIncMax] at h1
  omega

/-- **The stale case, as the trusted premise sees it**: at the end-state
fixture `c₂ Rn` (its check taken at `Rn`, the other threads' references
folded into `RR Rn`; not a replay of the crowd's run) the global
invariant and the pending records hold, the get's
window is checked with its pending increment in the ledger (the runtime's
`fetch_sub` still to run, lean.h:735-737), no step of the rely
(`PendStepX`, through `PendStepX.toPendStep`) commits it, and `Headroom`
fails at every charge of stale checks. -/
theorem crowd :
    (c₂ Rn).Inv ∧ (c₂ Rn).PendingWF ∧
      PendingOp.refGet 0x100 0x40 .checked (.persistent []) ∈ (c₂ Rn).pend ∧
      InFlight.incPending 0x40 ∈ (c₂ Rn).L ∧
      (∀ c p s', s'.pend = [.refGet 0x100 0x40 .incd (.persistent [])] → ¬ PendStepX A c p (c₂ Rn) s') ∧
      ∀ S, ¬ Headroom (c₂ Rn).V.heap (c₂ Rn).L (c₂ Rn).D S :=
  ⟨inv_n, pendWF_n, List.mem_singleton_self _, by decide,
    fun c p s' hp h => crowd_no_commit c p s' hp h.toPendStep, crowd_not_headroom⟩

end LeanObjectModelTests.GetCommitGuard
