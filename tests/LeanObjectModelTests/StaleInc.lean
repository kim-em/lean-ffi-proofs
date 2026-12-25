/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GetSplit
import LeanObjectModelTests.ArrayGlobal

/-!
# Other threads' increments whose relaxed tests read stale counts

The runtime's increments test the count with a relaxed load before their
atomic add (`lean_inc_ref_n`, an array copy's per-element `lean_inc`), so
a test may read a count older than the one its add lands on
(RELAXRF, OPSPLIT 2). Another thread's primitive is modelled with its
increments' tests read at the current count (`EnvPrim`), then adjusted
(`EnvStale`, `IncAdjusts`): a skip the model recorded becomes the write
`rc - 1` of a test that read an unfrozen count (a stale pass,
`IncAdjust.pass`), and a write the model made is undone into a skip of a
test that read a frozen one (a stale skip, `IncAdjust.skip`).

- **A whole increment's stale pass** (`envInc_pass`): the box frozen at
  `LEAN_RC_STICKY`, another thread's `lean_inc_ref` is modelled as a
  skip (`envInc_prim`), its stale test passes and writes
  `LEAN_RC_STICKY - 1`, the skip gone. The global invariant, the frozen
  bound, `LedgerWF`, `KeepsBound` and `KeepsSum` hold across it.
- **A whole increment's stale skip** (`envSkip`): the box at
  `LEAN_RC_STICKY_DROP`, the modelled write to one below it undone into
  a skip recorded at `LEAN_RC_STICKY_DROP`, which `LedgerWF` allows with
  no release in flight; the skip is of a count above `LEAN_RC_STICKY`
  (`envSkip_not_untracked`: `SkipsUntracked` fails, `SkipsBounded` holds).
- **A resolution's stale pass** (`resolve_r`): another thread's pending
  release resolved into an increment at the frozen count, its modelled
  skip replaced by the write `LEAN_RC_STICKY - 1` (`PendStep.resolve`,
  widened by `IncAdjusts`), with the same checks (`resolve_keeps`).
- **An array copy's element pass** (`CopyF.envCopy_pass`): another
  thread's `lean_copy_expand_array` of an array holding a frozen element
  twice, modelled as two skips (`Prim.copyArray`, `CopyArraySkips`
  unchanged), one of whose stale tests passes; the same checks
  (`CopyF.envCopy_keeps`). With the remaining skip listed first
  (`CopyF.envCopy_pass'`) the ledger conjunct before OPSPLIT 2
  (`LedgerStepD`) fails (`CopyF.envCopy_not_ledgerD`), which forces
  `EnvStepP.ledger`'s `LedgerStepS`.

The fixtures are synthetic witnesses of the relation: each frozen
count is reconciled with a few references by a `reset` correction
(`LS`), not reached by a run of increments that froze an already-shared
object, and the older count a stale test read is not a state of the
fixture. The runtime histories they stand for (an object shared, then
frozen by other threads' increments while one thread's test read the
count before) have counts near `LEAN_RC_STICKY`, so about `2^31 - 2^28`
references, which no concrete fixture holds.

- **Checks at a frozen count** (`beginFrozen`): an acquisition's check
  at `LEAN_RC_STICKY` (its relaxed test read an older, unfrozen count) is
  a `PendStep.begin`; the premise before OPSPLIT 2 (`isUnstuckMt`) fails
  there (`begin_old_fails`).
-/

namespace LeanObjectModelTests.StaleInc

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.GetSplit (Vw rdR setRc_Vw countWord_Vw apart_Vw gx gx_extent lw pendRel_T)

private abbrev A : AddrProfile := .aarch64_va48

def S : Int := Layout.rcSticky
def SD : Int := Layout.rcStickyDrop

/-- Every other-thread rule's parameters, unconstrained. -/
abbrev EnvStep₀ (c p : Nat → Nat) (s s' : GState) : Prop :=
  EnvStepP A [] (fun _ => False) (fun _ => False) (fun _ => 0) c p s s'

def pInc : Nat → Nat := fun q => if q = 0x40 then 1 else 0

theorem held_inc (q : Nat) :
    heldOf [(0x40, 2)] q = heldOf [(0x40, 1)] q + pInc q - (fun _ => 0) q := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, pInc, e, beq_false_of_ne e]

/-! ## A whole increment's stale pass -/

/-- The box's correction: its count `-rc` against its two references,
one held, one its persistent ref's slot. A `reset` entry is the form a
`lean_mark_mt` correction takes, which would publish the box at the
frozen count with no earlier unstuck count to read stale; here it stands
instead for the references a real run would hold at a count near
`LEAN_RC_STICKY` (about `2^31 - 2^28` of them), so that the fixture is
small: these are tests of the model relation, its stale reads synthetic
(the count the test read is not a state of this run). -/
def LS (rc : Int) : List InFlight := [.reset 0x40 (-rc - 2)]

/-- `LedgerWF` with the box's correction, a skip of it (the box then at
most `LEAN_RC_STICKY_DROP` with its releases in flight) and an edge's
pending increment. -/
theorem ledgerWF_LS (g : GState) (rc : Int) (hrc : rc < -2) (b : Nat)
    (hL : ∀ x ∈ g.L, x = .reset b (-rc - 2) ∨ x = .skippedInc b ∨ x = .edgeInc 0x100 0x40)
    (hb : ∀ o, g.V.heap b = some o → .skippedInc b ∈ g.L →
      o.1.rc + g.pendRel b ≤ Layout.rcStickyDrop) :
    g.LedgerWF := by
  refine ⟨fun a o ho hu => ?_, fun a d hx => ?_⟩
  · rcases hu with hx | ⟨d, hd, hx⟩
    · rcases hL _ hx with e | e | e <;> cases e
      exact .inr (hb o ho hx)
    · rcases hL _ hx with e | e | e <;> cases e
      omega
  · rcases hL _ hx with e | e | e <;> cases e
    omega

/-- The box frozen at `LEAN_RC_STICKY`, reconciled by its correction. -/
def e₀ : GState :=
  ⟨Vw S gx, rdR S, heldOf [(0x40, 1)], LS S, [], [], [], [], [], [.staleCheck 0 0x40]⟩

/-- The increment as modelled at the current count: a skip. -/
def e₁ : GState :=
  ⟨Vw S gx, setRcBytes (rdR S) S, heldOf [(0x40, 2)],
    LS S ++ List.replicate (incSkipped (RelySteps.box S).1.rc 1) (.skippedInc 0x40), [], [], [], [], [],
    [.staleCheck 0 0x40]⟩

/-- Its stale test passed: the count written to `LEAN_RC_STICKY - 1`, no
skip. -/
def e₂ : GState :=
  ⟨Vw (S - 1) gx, setRcBytes (setRcBytes (rdR S) S) (S - 1), heldOf [(0x40, 2)], LS S, [], [], [], [], [],
    []⟩

theorem inv_e₀ : e₀.Inv :=
  ⟨globalCount_of_check (l := lw S gx) (hl := [(0x40, 1)]) (L := LS S) (by decide), fun _ h => by cases h⟩

theorem inc_e₁ : IncRefN 0x40 1 e₀.V e₀.rd (.ok (e₁.V, e₁.rd)) :=
  ⟨RelySteps.box S, rfl, by
      show Vw S gx = { Vw S gx with heap := (Vw S gx).heap.setRc 0x40 (incRefN (RelySteps.box S).1.rc 1) }
      rw [show incRefN (RelySteps.box S).1.rc 1 = S by decide, setRc_Vw],
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

/-- **The modelled increment** (`EnvPrim`, `Prim.incRefN`): at the frozen
count, a skip. -/
theorem envInc_prim : EnvPrim A (fun _ => 0) pInc e₀ e₁ := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) e₀ e₁.V e₁.rd e₁.L :=
    .incRefN (o := RelySteps.box S) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gx_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gx_extent) (by decide) inc_e₁
  obtain ⟨o, ho, hinv⟩ := inv_e₀.incRefN (a := 0x40) (n := 1) List.not_mem_nil
    (fun o ho => by cases ho; unfold RcRange; decide) inc_e₁
  cases ho
  refine ⟨hp, funext held_inc, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have e : heldOf [(0x40, 2)] = fun c => e₀.held c + if c = 0x40 then 1 else 0 :=
    funext fun q => by rw [held_inc]; try simp [e₀, pInc]
  unfold GState.Inv; rw [show e₁.held = heldOf [(0x40, 2)] from rfl, e]; exact hinv

/-- **The stale pass** (`IncAdjust.pass`): the skip the model recorded
becomes the write `LEAN_RC_STICKY - 1`. -/
theorem pass_e : IncAdjust A e₀.V.heap e₀.L e₀.pendRel e₀.D PendingOp.staleCheck e₀.pend
    e₁.V e₁.rd e₁.L e₁.pend e₂.V e₂.rd e₂.L e₂.pend :=
  .pass (o := RelySteps.box S) (t := 0) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx_extent) (by decide)
    (by decide)
    ⟨RelySteps.box S, rfl, by
        show Vw (S - 1) gx = { Vw S gx with heap := (Vw S gx).heap.setRc 0x40 ((RelySteps.box S).1.rc - 1) }
        rw [show (RelySteps.box S).1.rc - 1 = S - 1 from rfl, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (by decide) ⟨RelySteps.box S, rfl, by decide⟩

/-- **Another thread's whole increment with a stale pass** (`EnvStepP.stale`). -/
theorem envInc_pass : EnvStep₀ (fun _ => 0) pInc e₀ e₂ :=
  .stale ⟨e₁, envInc_prim, .tail .refl pass_e, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The forced change to the operations-in-flight frame**
(`OtherStepP.pend_eq`, `EnvStepP.pend_eq`): the stale pass consumes its
check's record, so the operations in flight change, though the step is
no operation's own (`PendStep`): the frame before the checks were recorded, `s'.pend =
s.pend ∨ PendStep …`, fails across it, and `EnvStale`'s old frame
(`s'.pend = g₁.pend`) with it. -/
theorem envInc_not_oldFrame :
    ¬ (e₂.pend = e₀.pend ∨ PendStep A (fun _ => 0) pInc e₀ e₂) ∧ e₂.pend ≠ e₁.pend := by
  refine ⟨fun h => ?_, by decide⟩
  rcases h with h | h
  · exact absurd h (by decide)
  · generalize hq : pInc = q at h
    generalize hc : (fun _ => 0 : Nat → Nat) = c at h
    cases h <;> simp_all [e₀, e₂]
    exact absurd (congrFun ‹heldOf [(64, 2)] = heldOf [(64, 1)]› 64) (by decide)

/-- The modelled step skips at the frozen count; the stale one writes
`LEAN_RC_STICKY - 1` with no skip. -/
example : e₁.L = LS S ++ [.skippedInc 0x40] ∧ e₂.L = LS S ∧
    e₂.V.heap 0x40 = some (RelySteps.box (S - 1)) := ⟨by decide, rfl, rfl⟩

/-- **The global invariant, the frozen bound and `LedgerWF` hold after
it**, and **`KeepsBound` and `KeepsSum` across it** (`EnvStepP.inv`,
`EnvStepP.keepsBound`, `EnvStepP.keepsSum`); the count with its releases
in flight is lowered. -/
theorem envInc_keeps : e₂.Inv ∧ e₀.FrozenBound 0x40 ∧ e₂.FrozenBound 0x40 ∧ e₀.LedgerWF ∧
    e₂.LedgerWF ∧ e₀.KeepsBound e₂ ∧ e₀.KeepsSum e₂ :=
  ⟨envInc_pass.inv inv_e₀ (GState.DelShape.empty rfl rfl),
    ⟨RelySteps.box S, rfl, by decide, by rw [pendRel_T e₀ (by decide) rfl rfl]; decide⟩,
    ⟨RelySteps.box (S - 1), rfl, by decide, by rw [pendRel_T e₂ (by decide) rfl rfl]; decide⟩,
    ledgerWF_LS e₀ S (by decide) 0x40 (by decide) fun _ _ h => absurd h (by decide),
    ledgerWF_LS e₂ S (by decide) 0x40 (by decide) fun _ _ h => absurd h (by decide),
    envInc_pass.keepsBound, envInc_pass.keepsSum⟩

/-! ## An acquisition's check at a frozen count -/

/-- The check passed at the frozen count: one `incPending` entry, the
record parking the thread's reference as its lender. -/
def eB : GState :=
  ⟨Vw S gx, rdR S, fun q => heldOf [(0x40, 1)] q + if q = 0x40 then 1 else 0,
    LS S ++ List.replicate 1 (.incPending 0x40), [], [], [], [], [],
    [.acquire 0x40 1 (.parked 0x40), .staleCheck 0 0x40]⟩

/-- **An acquisition's check at `LEAN_RC_STICKY`** (`PendStep.begin`): its
relaxed test read an older, unfrozen count; the state's is frozen. -/
theorem beginFrozen : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) e₀ eB :=
  .begin (a := 0x40) (n := 1) (l := .parked 0x40) (o := RelySteps.box S) (Nat.le_refl _) (by decide) rfl
    List.not_mem_nil rfl (countWord_Vw _ _ gx_extent (by unfold RcRange; decide)) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => by cases h) (fun _ h => by cases h)

/-- **The premise before OPSPLIT 2 fails there** (`isUnstuckMt`, the count
above `LEAN_RC_STICKY`): the widening is needed for this check. -/
theorem begin_old_fails : isUnstuckMt (RelySteps.box S).1.rc = false := by decide

/-! ## A whole increment's stale skip -/

/-- The box at `LEAN_RC_STICKY_DROP`, one reference held. -/
def f₀ : GState := ⟨Vw SD gx, rdR SD, heldOf [(0x40, 1)], LS SD, [], [], [], [], [], []⟩

/-- The increment as modelled at the current count: the write
`LEAN_RC_STICKY_DROP - 1`. -/
def f₁ : GState :=
  ⟨Vw (SD - 1) gx, setRcBytes (rdR SD) (SD - 1), heldOf [(0x40, 2)],
    LS SD ++ List.replicate (incSkipped (RelySteps.box SD).1.rc 1) (.skippedInc 0x40), [], [], [], [], [],
    []⟩

/-- Its stale test read a frozen count and skipped: the write undone, a
skip recorded. -/
def f₂ : GState :=
  ⟨Vw SD gx, setRcBytes (setRcBytes (rdR SD) (SD - 1)) SD, heldOf [(0x40, 2)],
    (LS SD ++ List.replicate (incSkipped (RelySteps.box SD).1.rc 1) (.skippedInc 0x40)) ++ [.skippedInc 0x40],
    [], [], [], [], [], []⟩

theorem inv_f₀ : f₀.Inv :=
  ⟨globalCount_of_check (l := lw SD gx) (hl := [(0x40, 1)]) (L := LS SD) (by decide), fun _ h => by cases h⟩

theorem inc_f₁ : IncRefN 0x40 1 f₀.V f₀.rd (.ok (f₁.V, f₁.rd)) :=
  ⟨RelySteps.box SD, rfl, by
      show Vw (SD - 1) gx = { Vw SD gx with heap := (Vw SD gx).heap.setRc 0x40 (incRefN (RelySteps.box SD).1.rc 1) }
      rw [show incRefN (RelySteps.box SD).1.rc 1 = SD - 1 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem envSkip_prim : EnvPrim A (fun _ => 0) pInc f₀ f₁ := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) f₀ f₁.V f₁.rd f₁.L :=
    .incRefN (o := RelySteps.box SD) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gx_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gx_extent) (by decide) inc_f₁
  obtain ⟨o, ho, hinv⟩ := inv_f₀.incRefN (a := 0x40) (n := 1) List.not_mem_nil
    (fun o ho => by cases ho; unfold RcRange; decide) inc_f₁
  cases ho
  refine ⟨hp, funext held_inc, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have e : heldOf [(0x40, 2)] = fun c => f₀.held c + if c = 0x40 then 1 else 0 :=
    funext fun q => by rw [held_inc]; try simp [f₀, pInc]
  unfold GState.Inv; rw [show f₁.held = heldOf [(0x40, 2)] from rfl, e]; exact hinv

/-- **The stale skip** (`IncAdjust.skip`): the count back to
`LEAN_RC_STICKY_DROP`, at most its count before the step, with its
releases in flight (none) at most `LEAN_RC_STICKY_DROP`. -/
theorem skip_f : IncAdjust A f₀.V.heap f₀.L f₀.pendRel f₀.D PendingOp.staleCheck f₀.pend
    f₁.V f₁.rd f₁.L f₁.pend f₂.V f₂.rd f₂.L f₂.pend :=
  .skip (o := RelySteps.box (SD - 1)) (o₀ := RelySteps.box SD) List.not_mem_nil rfl rfl (by decide)
    (by decide) (by decide) (by rw [pendRel_T f₀ (by decide) rfl rfl]; decide)
    (countWord_Vw _ _ gx_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx_extent)
    ⟨RelySteps.box (SD - 1), rfl, by
        show Vw SD gx = { Vw (SD - 1) gx with heap := (Vw (SD - 1) gx).heap.setRc 0x40 ((RelySteps.box (SD - 1)).1.rc + 1) }
        rw [show (RelySteps.box (SD - 1)).1.rc + 1 = SD by decide, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem envSkip : EnvStep₀ (fun _ => 0) pInc f₀ f₂ :=
  .stale ⟨f₁, envSkip_prim, .tail .refl skip_f, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The skip is of a count above `LEAN_RC_STICKY`**: the ledger conjunct
before OPSPLIT 2 (`SkipsUntracked`) fails for it; `SkipsBounded` holds
(`EnvStepP.ledger`). -/
theorem envSkip_not_untracked : ¬ SkipsUntracked f₀.L f₂.L f₂.V.heap ∧ f₀.SkipsBounded f₂ :=
  ⟨fun h => by
    have := h 0x40 (RelySteps.box SD) (by decide) rfl
    revert this; decide,
   let ⟨_, _, _, h⟩ := envSkip.ledger (GState.DelShape.empty rfl rfl); h⟩

/-- **The global invariant, the frozen bound, `LedgerWF`, `KeepsBound`
and `KeepsSum` across the skip**: the box, undercounted after it, at
`LEAN_RC_STICKY_DROP` with no release in flight. -/
theorem envSkip_keeps : f₂.Inv ∧ f₀.FrozenBound 0x40 ∧ f₂.FrozenBound 0x40 ∧ f₀.LedgerWF ∧
    f₂.LedgerWF ∧ f₀.KeepsBound f₂ ∧ f₀.KeepsSum f₂ :=
  ⟨envSkip.inv inv_f₀ (GState.DelShape.empty rfl rfl),
    ⟨RelySteps.box SD, rfl, by decide, by rw [pendRel_T f₀ (by decide) rfl rfl]; decide⟩,
    ⟨RelySteps.box SD, rfl, by decide, by rw [pendRel_T f₂ (by decide) rfl rfl]; decide⟩,
    ledgerWF_LS f₀ SD (by decide) 0x40 (by decide) fun _ _ h => absurd h (by decide),
    ledgerWF_LS f₂ SD (by decide) 0x40 (by decide) fun o ho _ => by
      cases ho; rw [pendRel_T f₂ (by decide) rfl rfl]; decide,
    envSkip.keepsBound, envSkip.keepsSum⟩

/-! ## A resolution's stale pass

An edge writer copying into `R` (`0x100`) has stored its slot to the box,
its increment outstanding (`edgeInc`). The box is frozen at
`LEAN_RC_STICKY`; the resolution's `lean_inc` is modelled as a skip, and
its stale test passes, writing `LEAN_RC_STICKY - 1` (`PendStep.resolve`
with `IncAdjusts`). -/

/-- The paused copy's fresh array, its slot written to the box. -/
def Rd : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x40])

/-- The copy's shared source, holding the box. -/
def SA : Obj := (⟨-1, 0, 0, Layout.tagArray⟩, .array 1 [0x40])

def lr : List (Nat × Obj) := [(0x40, RelySteps.box S), (0x100, Rd), (0x500, SA)]

/-- The caller's reference to the box, the copier's to its array and its
source. -/
def hlr : List (Nat × Nat) := [(0x40, 1), (0x100, 1), (0x500, 1)]

def Vr : AllocView := ⟨.ofList lr, [], [(0x40, 16), (0x100, 32), (0x500, 32)]⟩

/-- The copier's record: one slot stored, its increment outstanding. -/
def Wr : EdgeWriter := ⟨0x100, .copy 0x500, 1, 1, [0]⟩

def r₀ : GState :=
  ⟨Vr, readerOf lr, heldOf hlr, LS S ++ [.edgeInc 0x100 0x40], [], [], [], [], [],
    [.writer Wr, .staleCheck 0 0x40]⟩

/-- After the resolution with its stale pass: the box at
`LEAN_RC_STICKY - 1`, the edge's increment done, no skip. -/
def r₁ : GState :=
  ⟨{ Vr with heap := Vr.heap.setRc 0x40 ((RelySteps.box S).1.rc - 1) },
    setRcBytes (setRcBytes (readerOf lr) (incRefN (RelySteps.box S).1.rc 1)) ((RelySteps.box S).1.rc - 1),
    heldOf hlr, LS S, [], [], [], [], [], [.writer { Wr with out := [] }]⟩

theorem setRc_Vr : Vr.heap.setRc 0x40 S = Vr.heap := by
  funext a
  by_cases h : a = 0x40
  · subst h; simp [LeanHeap.setRc, Vr, lr, LeanHeap.ofList, List.lookup]; rfl
  · simp [LeanHeap.setRc, h]

theorem inv_r₀ : r₀.Inv :=
  ⟨globalCount_of_check (l := lr) (hl := hlr) (L := r₀.L) (D := []) (by decide),
    fun _ h => by cases h⟩

theorem countWord_r (rd : ByteReader) (hb : BytesAt rd 0x40 (rcBytes S)) : CountWordAt A Vr rd 0x40 :=
  ArrayGlobal.countWordAt_ofList (o := RelySteps.box S) rfl (by decide) (by unfold RcRange; decide) hb
    (by decide) (by decide) (by decide) (by decide)

theorem apart_r : Vr.CountApart 0x40 :=
  ArrayGlobal.countApart_ofList (by decide) (by decide) (by decide)

theorem inc_r : IncRefN 0x40 1 Vr (readerOf lr) (.ok (Vr, setRcBytes (readerOf lr) (incRefN (RelySteps.box S).1.rc 1))) :=
  ⟨RelySteps.box S, rfl, by
      show Vr = { Vr with heap := Vr.heap.setRc 0x40 (incRefN (RelySteps.box S).1.rc 1) }
      rw [show incRefN (RelySteps.box S).1.rc 1 = S by decide, setRc_Vr],
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

/-- **The stale pass of the resolution's increment** (`IncAdjust.pass`). -/
theorem pass_r : IncAdjust A r₀.V.heap r₀.L r₀.pendRel r₀.D (fun _ c => PendingOp.staleCheck 0 c) r₀.pend
    Vr (setRcBytes (readerOf lr) (incRefN (RelySteps.box S).1.rc 1))
    (LS S ++ List.replicate (incSkipped (RelySteps.box S).1.rc Wr.out.length) (.skippedInc 0x40))
    (r₀.pend.map fun op => if op = .writer Wr then .writer { Wr with out := [] } else op)
    r₁.V r₁.rd r₁.L r₁.pend :=
  .pass (o := RelySteps.box S) (t := 0) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_r _ (setRcBytes_at _ _)) apart_r (by decide) (by decide)
    ⟨RelySteps.box S, rfl, rfl, setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (by decide) ⟨RelySteps.box S, rfl, by decide⟩

/-- **The resolution with its stale pass** (`PendStep.resolve`). -/
theorem resolve_r : PendStep A (fun _ => 0) (fun _ => 0) r₀ r₁ :=
  .resolve (w := Wr) (a := 0x40) (o := RelySteps.box S) (L₀ := LS S) List.mem_cons_self
    (List.cons_ne_nil _ _) (fun k hk => by simp only [Wr, List.mem_singleton] at hk; subst hk; rfl)
    (fun _ h => by cases h) List.not_mem_nil rfl (by unfold RcRange; decide) (countWord_r _ (by decide))
    (fun _ _ _ => apart_r) (by decide) inc_r (List.Perm.refl _) (.tail .refl pass_r)
    rfl rfl rfl rfl rfl rfl

/-- **The forced change to `PendStep.resolve`'s frame**: its stale pass
consumes the resolving thread's check record, so the operations in flight
after it are not the writer's record updated alone (the premise before
the checks were recorded, `s'.pend = s.pend.map …`). -/
theorem resolve_not_oldFrame :
    r₁.pend ≠ r₀.pend.map fun op => if op = .writer Wr then .writer { Wr with out := [] } else op := by
  decide

/-- Modelled at the current count the increment skips; the stale pass
writes `LEAN_RC_STICKY - 1` and drops the skip. -/
example : incSkipped (RelySteps.box S).1.rc Wr.out.length = 1 ∧ r₁.L = LS S ∧
    r₁.V.heap 0x40 = some (RelySteps.box (S - 1)) := ⟨by decide, rfl, by decide⟩

/-- **The global invariant, the frozen bound, `LedgerWF`, `KeepsBound` and
`KeepsSum` across the resolution** (`PendStep.inv`, `PendStep.keepsBound`,
`PendStep.keepsSum`). -/
theorem resolve_keeps : r₁.Inv ∧ r₀.FrozenBound 0x40 ∧ r₁.FrozenBound 0x40 ∧ r₀.LedgerWF ∧
    r₁.LedgerWF ∧ r₀.KeepsBound r₁ ∧ r₀.KeepsSum r₁ :=
  ⟨resolve_r.inv inv_r₀,
    ⟨RelySteps.box S, rfl, by decide, by rw [pendRel_T r₀ (by decide) rfl rfl]; decide⟩,
    ⟨RelySteps.box (S - 1), by decide, by decide, by rw [pendRel_T r₁ (by decide) rfl rfl]; decide⟩,
    ledgerWF_LS r₀ S (by decide) 0x40 (by decide) fun _ _ h => absurd h (by decide),
    ledgerWF_LS r₁ S (by decide) 0x40 (by decide) fun _ _ h => absurd h (by decide),
    resolve_r.keepsBound, resolve_r.keepsSum⟩

/-! ## An array copy's element increment with a stale pass

A shared array `S` (`0x500`, at `-2`) holds the `ByteArray` at `0x800`
twice; the element is frozen at `LEAN_RC_STICKY`, reconciled by a
marking's correction. Another thread's `lean_copy_expand_array` of `S`
is modelled with both element increments skipping (`Prim.copyArray`,
`CopyArraySkips`, unchanged); one's stale test passes, writing
`LEAN_RC_STICKY - 1` and dropping one skip (`IncAdjust.pass`). -/

namespace CopyF

open LeanObjectModelTests.ArrayGlobal (sarr anyFresh countWordAt_ofList countApart_ofList)

/-- An `Array` at the count `rc` holding the element `e` twice. -/
def arr2 (rc : Int) (e : Nat) : Obj := (⟨rc, 0, 0, Layout.tagArray⟩, .array 2 [e, e])

def l : List (Nat × Obj) := [(0x500, arr2 (-2) 0x800), (0x800, sarr S)]

def hl : List (Nat × Nat) := [(0x500, 2)]

/-- The element's correction: its count `-LEAN_RC_STICKY` against its two
edges. -/
def L₀ : List InFlight := [.reset 0x800 (-S - 2)]

/-- The invocation's reference to `S`. -/
def own : Nat → Nat := heldOf [(0x500, 1)]

def V : AllocView := ⟨.ofList l, [], [(0x500, 40), (0x800, 27)]⟩

def rd : ByteReader := readerOf l

theorem heap_S : V.heap 0x500 = some (arr2 (-2) 0x800) := rfl

theorem inv : GlobalInv V (heldOf hl) L₀ [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem own_le (q : Nat) : own q ≤ heldOf hl q := by
  simp only [own, hl, heldOf, List.lookup]
  by_cases h : q = 0x500
  · subst h; decide
  · simp [beq_false_of_ne h]

theorem refs_S : (ObjBody.array 2 [0x800, 0x800]).refs = [0x800, 0x800] := rfl

theorem not_exhausts {c : Nat} (h : DropExhausts (V.heap.incEach [0x800, 0x800]) 0x500 c) : False := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    have hR0 : R = [] := by
      cases R with
      | nil => rfl
      | cons b R => exact absurd (ih b List.mem_cons_self) id
    subst hR0
    have key : ∀ p ∈ l, ((V.heap.incEach [0x800, 0x800]) p.1).all fun o =>
        (rcKind o.1.rc).logical.all fun n => 1 < n := by decide
    obtain ⟨o₁, ho₁, -⟩ := LeanHeap.incEach_some ho
    have k := key (c, o₁) (mem_of_lookup ho₁)
    simp only [ho, Option.all_some, hn] at k
    have hlt : 1 < n := by simpa using k
    have hle' : n ≤ edgesFrom (V.heap.incEach [0x800, 0x800]) [] c + (if c = 0x500 then 1 else 0) := hle
    have h0 : edgesFrom (V.heap.incEach [0x800, 0x800]) [] c = 0 := rfl
    split at hle' <;> omega

theorem countWord_e : CountWordAt A V rd 0x800 :=
  countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide) (by decide)
    (by simp) (by decide)

theorem countWord_S : CountWordAt A V rd 0x500 :=
  countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide) (by decide)
    (by simp) (by decide)

theorem copyPre : CopyArrayPreGlobal A (heldOf hl) own L₀ [] 0x500 false V rd := by
  refine ⟨inv, own_le, by decide, _, _, _, heap_S,
    (by decide : ObjAt A rd 0x500 (arr2 (-2) 0x800)).arraySourceAt, by decide, by decide,
    fun h => absurd h (by decide), fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, ?_⟩⟩
  · rw [refs_S] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc; subst hc
    exact ⟨countWord_e, fun _ _ _ => countApart_ofList (by decide) (by simp) (by decide)⟩
  rw [refs_S]
  refine ⟨inv, own_le, by decide, fun _ _ _ hc => (not_exhausts hc).elim, fun c hc => ?_,
    fun c hc => absurd hc fun h => not_exhausts h⟩
  rcases hc with rfl | ⟨b, ob, hb, -, -⟩
  · exact countWord_S
  · exact (not_exhausts hb).elim

/-- The copy, at `0xa00`. -/
def o : Obj := copyArrayObj (arr2 (-2) 0x800).1 (expandCap 2 false) [0x800, 0x800]

def rd₁ : ByteReader := fun x =>
  if 0xa00 ≤ x ∧ x < 0xa28 then readerOf [(0xa00, o)] x else rd x

/-- After the increments: the element still at `LEAN_RC_STICKY`, both
skipped, no byte written. -/
def V₂ : AllocView := { (V.addObj 0xa00 o) with heap := (V.addObj 0xa00 o).heap.incEach [0x800, 0x800] }

theorem inc : IncEach (ObjBody.array 2 [0x800, 0x800]).refs (V.addObj 0xa00 o) rd₁ V₂ rd₁ := by
  rw [refs_S]
  refine ⟨rfl, fun x _ => rfl, fun c oc hc hne => ?_⟩
  by_cases h : c = 0x800
  · subst h
    have e : (V.addObj 0xa00 o).heap 0x800 = some (sarr S) := rfl
    rw [e] at hc; cases hc; exact absurd (by decide) hne
  · have e : [0x800, 0x800].count c = 0 := by simp [Ne.symm h]
    rw [e] at hne; exact absurd rfl hne

/-- After the drop of `S`: `S` at `-1`. -/
def V' : AllocView := { V₂ with heap := V₂.heap.setRc 0x500 (-1) }

def rd' : ByteReader := fun x =>
  if 0x500 ≤ x ∧ x < 0x504 then (rcBytes (-1))[x - 0x500]? else rd₁ x

theorem dec : DecRef 0x500 V₂ rd₁ (.ok (V', rd')) := by
  refine ⟨arr2 (-2) 0x800, rfl, ?_⟩
  show RcUpdate (fun _ => -1) 0x500 V₂ rd₁ V' rd'
  refine ⟨arr2 (-2) 0x800, rfl, rfl, fun x hx => ?_, ?_⟩
  · simp only [rd']; split
    · omega
    · rfl
  · intro i hi
    have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
    simp only [rd', show 0x500 ≤ 0x500 + i ∧ 0x500 + i < 0x504 by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hi

theorem run : CopyExpandArray anyFresh 0x500 false V rd (.ok (0xa00, V', rd')) := by
  refine ⟨(arr2 (-2) 0x800).1, 2, [0x800, 0x800], rfl, ?_⟩
  refine ⟨⟨by decide, by decide, by decide, fun c oc hc => ?_, fun q hq => by simp [V] at hq,
    fun b hb => ?_⟩, rd₁, fun x hx => ?_, by decide, ⟨V₂, rd₁, inc, dec⟩⟩
  · have hm := mem_of_lookup hc
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e <;> cases e <;> decide
  · simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · have hx' : ¬ (0xa00 ≤ x ∧ x < 0xa28) := by
      have : o.extent = 40 := by decide
      change x < 0xa00 ∨ 0xa00 + o.extent ≤ x at hx
      rw [this] at hx; omega
    simp only [rd₁, hx', ite_false]

/-- The modelled skips: both of the element's increments. -/
def L₂ : List InFlight := [.skippedInc 0x800, .skippedInc 0x800]

theorem skips : CopyArraySkips V.heap V'.heap 0x500 0xa00 L₂ := by
  refine ⟨_, heap_S, fun h => absurd h (by decide), fun _ => ⟨o, rfl, L₂, [], ⟨fun x hx => ⟨0x800, by simpa [L₂] using hx⟩, fun c => ?_⟩,
    .inl ⟨_, _, rfl, rfl, by decide⟩, by simp⟩⟩
  by_cases h : c = 0x800
  · subst h; decide
  · have e : o.2.refs.count c = 0 := by
      simp [o, copyArrayObj, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm h]
    have e' : L₂.count (.skippedInc c) = 0 := by simp [L₂, Ne.symm h]
    simp only [e, e']
    cases V.heap.set 0xa00 o c <;> rfl

def g : GState := ⟨V, rd, heldOf hl, L₀, [], [], [], [], [], [.staleCheck 0 0x800]⟩

theorem copyPrim : Prim A (single 0x500) (single 0xa00) g V' rd' (L₀ ++ L₂) :=
  .copyArray (s := g) (own := own) copyPre
    (fun c oc hc => by
      have hm := mem_of_lookup hc
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> decide)
    (fun c oc hc => by
      have hm := mem_of_lookup hc
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> (unfold RcRange; decide))
    run (fun x hx => ⟨0x800, .inl (by simpa [L₂] using hx)⟩) (fun o ho h => by cases ho; exact absurd h (by decide)) skips

def g₁ : GState := ⟨V', rd', fun q => heldOf hl q + single 0xa00 q - single 0x500 q, L₀ ++ L₂,
  [], [], [], [], [], [.staleCheck 0 0x800]⟩

/-- The element's count word after the copy, read and written at `0x800`. -/
def rdE (rc : Int) : ByteReader := fun x =>
  if 0x800 ≤ x ∧ x < 0x804 then (rcBytes rc)[x - 0x800]? else rd' x

/-- After the stale pass: the element at `LEAN_RC_STICKY - 1`, one skip. -/
def g₂ : GState := ⟨{ V' with heap := V'.heap.setRc 0x800 ((sarr S).1.rc - 1) }, rdE (S - 1), g₁.held,
  L₀ ++ [.skippedInc 0x800], [], [], [], [], [], []⟩

theorem hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent := fun c oc hc => by
  have hm := mem_of_lookup hc
  simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with e | e <;> cases e <;> decide

theorem hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c oc hc => by
  have hm := mem_of_lookup hc
  simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with e | e <;> cases e <;> (unfold RcRange; decide)

/-- **The modelled copy** (`Prim.copyArray`, its skips `CopyArraySkips`):
both element increments skip at the frozen count. -/
theorem envCopy_prim : EnvPrim A (single 0x500) (single 0xa00) g g₁ := by
  obtain ⟨_, _, _, -, -, -, L₂', hS', -, -, hG, -⟩ := copyPre.copy_skips hext hrange run
  exact ⟨copyPrim, rfl, rfl, ⟨hG.1.perm ((hS'.perm skips).append_left L₀), hG.2⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The shared spec asks both skips: one alone is no `CopyArraySkips`
(`CopyArraySkips.perm`). -/
example : ¬ CopyArraySkips V.heap V'.heap 0x500 0xa00 [.skippedInc 0x800] := fun h => by
  have := (skips.perm h).length_eq; simp [L₂] at this

/-- The heap after the copy, as a list. -/
def l' : List (Nat × Obj) := [(0x500, arr2 (-1) 0x800), (0x800, sarr S), (0xa00, o)]

theorem heap_V' : V'.heap = LeanHeap.ofList l' := by
  funext x
  by_cases h1 : x = 0xa00
  · subst h1; decide
  by_cases h2 : x = 0x500
  · subst h2; decide
  by_cases h3 : x = 0x800
  · subst h3; decide
  · have e1 : (x == 0xa00) = false := beq_false_of_ne h1
    have e2 : (x == 0x500) = false := beq_false_of_ne h2
    have e3 : (x == 0x800) = false := beq_false_of_ne h3
    simp [V', V₂, V, l, l', LeanHeap.setRc, AllocView.addObj, LeanHeap.set, LeanHeap.incEach,
      LeanHeap.ofList, List.lookup, h1, h2, e1, e2, e3]

theorem apart_e : V'.CountApart 0x800 := by
  show AllocView.CountApart ⟨V'.heap, V'.pending, V'.blocks⟩ 0x800
  rw [heap_V']; exact countApart_ofList (by decide) (by decide) (by decide)

theorem countWord_e' : CountWordAt A V' rd' 0x800 := by
  show CountWordAt A ⟨V'.heap, V'.pending, V'.blocks⟩ rd' 0x800
  rw [heap_V']
  exact countWordAt_ofList (o := sarr S) rfl (by decide) (by unfold RcRange; decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem rdE_at (rc : Int) : BytesAt (rdE rc) 0x800 (rcBytes rc) := by
  intro i hi
  have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
  simp only [rdE, show 0x800 ≤ 0x800 + i ∧ 0x800 + i < 0x804 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem rdE_writes (rc : Int) : WritesOnly rd' (rdE rc) 0x800 4 := by
  intro x hx
  simp only [rdE]
  split
  · omega
  · rfl

/-- **The stale pass of one element increment** (`IncAdjust.pass`): one
skip the model recorded becomes the write `LEAN_RC_STICKY - 1`. -/
theorem pass_c : IncAdjust A g.V.heap g.L g.pendRel g.D PendingOp.staleCheck g.pend
    g₁.V g₁.rd g₁.L g₁.pend g₂.V g₂.rd g₂.L g₂.pend :=
  .pass (o := sarr S) (t := 0) List.not_mem_nil (by show V'.heap 0x800 = _; rw [heap_V']; rfl) (by decide)
    (by decide) countWord_e' apart_e (by decide) (by decide)
    ⟨sarr S, by show V'.heap 0x800 = _; rw [heap_V']; rfl, rfl, rdE_writes _, rdE_at _⟩
    (by decide) ⟨sarr S, rfl, by decide⟩

/-- **Another thread's array copy with an element's stale pass**
(`EnvStepP.stale`). -/
theorem envCopy_pass : EnvStep₀ (single 0x500) (single 0xa00) g g₂ :=
  .stale ⟨g₁, envCopy_prim, .tail .refl pass_c, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem heap_g₂ : g₂.V.heap 0x800 = some (sarr (S - 1)) := by
  show V'.heap.setRc 0x800 ((sarr S).1.rc - 1) 0x800 = _
  rw [heap_V']; rfl

/-- **The global invariant, the frozen bound, `LedgerWF`, `KeepsBound` and
`KeepsSum` across it**: the element, undercounted by its remaining skip,
at `LEAN_RC_STICKY - 1` with no release in flight. -/
theorem envCopy_keeps : g₂.Inv ∧ g.FrozenBound 0x800 ∧ g₂.FrozenBound 0x800 ∧ g.LedgerWF ∧
    g₂.LedgerWF ∧ g.KeepsBound g₂ ∧ g.KeepsSum g₂ :=
  ⟨envCopy_pass.inv inv (GState.DelShape.empty rfl rfl),
    ⟨sarr S, rfl, by decide, by rw [pendRel_T g (by decide) rfl rfl]; decide⟩,
    ⟨sarr (S - 1), heap_g₂, by decide, by rw [pendRel_T g₂ (by decide) rfl rfl]; decide⟩,
    ledgerWF_LS g S (by decide) 0x800 (by decide) fun _ _ h => absurd h (by decide),
    ledgerWF_LS g₂ S (by decide) 0x800 (by decide) fun o ho _ => by
      rw [heap_g₂] at ho; cases ho; rw [pendRel_T g₂ (by decide) rfl rfl]; decide,
    envCopy_pass.keepsBound, envCopy_pass.keepsSum⟩

/-- The same pass with its remaining skip listed first: the ledger is a
multiset, and `IncAdjust.pass` keeps it only up to permutation. -/
def g₃ : GState := { g₂ with L := .skippedInc 0x800 :: L₀ }

theorem envCopy_pass' : EnvStep₀ (single 0x500) (single 0xa00) g g₃ :=
  .stale ⟨g₁, envCopy_prim, .tail .refl (.pass (o := sarr S) (t := 0) List.not_mem_nil
    (by show V'.heap 0x800 = _; rw [heap_V']; rfl) (by decide) (by decide) countWord_e' apart_e
    (by decide) (by decide)
    ⟨sarr S, by show V'.heap 0x800 = _; rw [heap_V']; rfl, rfl, rdE_writes _, rdE_at _⟩
    (by decide) ⟨sarr S, rfl, by decide⟩),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The forced change to `EnvStepP.ledger`**: the ledger conjunct before
OPSPLIT 2 (`LedgerStepD`: the ledger extended, filtered, or extended by a
stale entry) fails across this stale pass; the conjunct now is
`LedgerStepS`. -/
theorem envCopy_not_ledgerD :
    ¬ LedgerStepD (fun _ => False) (· ∈ g.D) g.L g₃.L g₃.V.heap := by
  rintro ((⟨L₂, h, -⟩ | ⟨q, h, -⟩) | ⟨L₂, y, z, -, h, -⟩) <;>
    simp [g₃, g₂, g, L₀, InFlight.src] at h

end CopyF

/-! ## The check-time charge

A `lean_inc_ref_n` whose relaxed test read a count above `LEAN_RC_STICKY`
(`lean.h:686-688, 733`) has its add in flight; the model records the check
(`PendingOp.staleCheck`, `PendStep.staleCheck`) and `Headroom` charges one
maximal increment, `LEAN_RC_INC_MAX`, for each record in flight (`S`,
`GState.pendStale`) until its add lands (`IncAdjust.pass` erases the
record). The bound's room, `headroomIncs = 4094` maximal increments below
`LEAN_RC_STICKY`, so admits 2048 checks in flight at `LEAN_RC_STICKY`, and
4094 just above it, but not 4095; and each pass's guard follows from the
bound (`IncAdjust.guard_of_headroom`). -/

namespace Charge

/-- The box alone, at the count `rc`. -/
def H (rc : Int) : LeanHeap := .ofList [(0x40, RelySteps.box rc)]

theorem H_eq {rc : Int} {c : Nat} {o : Obj} (h : H rc c = some o) :
    c = 0x40 ∧ o = RelySteps.box rc := by
  simp only [H, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

/-- `n` stale checks of the box in flight. -/
def K (n : Nat) : Nat → Nat := fun a => if a = 0x40 then n else 0

/-- The bound before OPSPLIT 2, verbatim: no check charged. -/
def HeadroomOld (H : LeanHeap) (L : List InFlight) (D : List Nat) : Prop :=
  ∀ a o, H a = some o → a ∉ D → o.1.rc < 0 → Layout.rcStuckSt < o.1.rc →
    Layout.rcSticky - headroomIncs * Layout.rcIncMax ≤ o.1.rc - L.count (.incPending a) ∧
    (o.1.rc ≤ Layout.rcSticky ∨ Undercounts L a →
      o.1.rc + L.count (.decPending a) ≤ Layout.rcStickyDrop)

/-- **With no check in flight the bound is the old one.** -/
theorem headroom_zero_iff (H : LeanHeap) (L : List InFlight) (D : List Nat) :
    Headroom H L D (fun _ => 0) ↔ HeadroomOld H L D := by
  constructor
  · intro h a o h1 h2 h3 h4
    obtain ⟨k1, k2⟩ := h a o h1 h2 h3 h4
    simp only [Nat.mul_zero] at k1
    exact ⟨by omega, k2⟩
  · intro h a o h1 h2 h3 h4
    obtain ⟨k1, k2⟩ := h a o h1 h2 h3 h4
    exact ⟨by simp only [Nat.mul_zero]; omega, k2⟩

/-- **2048 checks in flight at `LEAN_RC_STICKY` are within the bound.** -/
theorem headroom_2048 : Headroom (H Layout.rcSticky) [] [] (K 2048) := by
  intro c o hc _ _ _
  obtain ⟨rfl, rfl⟩ := H_eq hc
  exact ⟨by decide, fun _ => by decide⟩

/-- After their passes (each lowering the count by one, `IncAdjust.pass`,
its record erased), the bound holds with none in flight. -/
example : Headroom (H (Layout.rcSticky - 2048)) [] [] (K 0) := by
  intro c o hc _ _ _
  obtain ⟨rfl, rfl⟩ := H_eq hc
  exact ⟨by decide, fun _ => by decide⟩

/-- Each of their passes meets its guard, from the bound: a count at most
`LEAN_RC_INC_MAX` below the one the bound saw (the pass's cap) is still
above `LEAN_RC_STUCK_ST + 1`. -/
example {r : Int} (hcap : Layout.rcSticky - Layout.rcIncMax ≤ r - 1) : Layout.rcStuckSt < r - 1 :=
  IncAdjust.guard_of_headroom (D := []) headroom_2048 (c := 0x40) (o₀ := RelySteps.box Layout.rcSticky)
    rfl (by simp) (by decide) (by decide) (by decide) hcap

/-- The margin is inclusive: 4094 checks in flight just above
`LEAN_RC_STICKY` are within the bound, -/
example : Headroom (H (Layout.rcSticky + 1)) [] [] (K 4094) := by
  intro c o hc _ _ _
  obtain ⟨rfl, rfl⟩ := H_eq hc
  exact ⟨by decide, fun _ => by decide⟩

/-- **and a 4095th is rejected.** -/
example : ¬ Headroom (H (Layout.rcSticky + 1)) [] [] (K 4095) := fun h => by
  have := (h 0x40 _ rfl (by simp) (by decide) (by decide)).1
  revert this; decide

/-- What the bound guards against, from `LEAN_RC_STICKY`: 4094 maximal
adds land `LEAN_RC_INC_MAX` above `LEAN_RC_STUCK_ST`, and the bound admits
4094 checks in flight there; a 4095th maximal add lands at
`LEAN_RC_STUCK_ST` itself, which a pass's guard rejects (its last
reference's write `rc - 1` with `rc - 1 = LEAN_RC_STUCK_ST`), and the bound
rejects 4095 checks in flight there. -/
example : Layout.rcSticky - (4094 * Layout.rcIncMax : Nat) = Layout.rcStuckSt + Layout.rcIncMax ∧
    Headroom (H Layout.rcSticky) [] [] (K 4094) ∧
    Layout.rcSticky - (4095 * Layout.rcIncMax : Nat) = Layout.rcStuckSt ∧
    ¬ Layout.rcStuckSt < Layout.rcSticky - (4095 * Layout.rcIncMax : Nat) ∧
    ¬ Headroom (H Layout.rcSticky) [] [] (K 4095) := by
  refine ⟨by decide, fun c o hc _ _ _ => ?_, by decide, by decide, fun h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := H_eq hc
    exact ⟨by decide, fun _ => by decide⟩
  · have := (h 0x40 _ rfl (by simp) (by decide) (by decide)).1
    revert this; decide

/-- **The charge on a run's own states**: thread 0's check of the box opens
its record (`PendStep.staleCheck`) at the frozen count `LEAN_RC_STICKY`,
the test having read an older, unfrozen one (`LEAN_RC_STICKY + 1`); `e₀`,
with it in flight, is within the bound charging the run's own records
(`GState.pendStale`), the pass's guard follows from that, and the pass
(`envInc_pass`) removes the charge. -/
def eN : GState := { e₀ with pend := [] }

theorem open_e : PendStep A (fun _ => 0) (fun _ => 0) eN e₀ :=
  .staleCheck (t := 0) (a := 0x40) (o := RelySteps.box S) (by decide) List.not_mem_nil
    List.not_mem_nil rfl (countWord_Vw _ _ gx_extent (by unfold RcRange; decide)) (by decide)
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem headroom_e₀ : Headroom e₀.V.heap e₀.L e₀.D e₀.pendStale := by
  intro c o hc _ h1 _
  have hm := mem_of_lookup (l := lw S gx) hc
  simp only [lw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by decide, fun _ => by decide⟩
  · exact absurd h1 (by decide)

example : e₀.pendStale 0x40 = 1 ∧ e₂.pendStale 0x40 = 0 := by decide

example {r : Int} (hcap : (RelySteps.box S).1.rc - Layout.rcIncMax ≤ r - 1) :
    Layout.rcStuckSt < r - 1 :=
  IncAdjust.guard_of_headroom headroom_e₀ (c := 0x40) (o₀ := RelySteps.box S) rfl List.not_mem_nil
    (by decide) (by decide) (by decide) hcap

/-- **Each pass is charged once** (`IncAdjusts.charged`): across the stale
pass of `e₀`, the box's count fell, by consuming its record, to at most
`LEAN_RC_INC_MAX` below its count before the step. -/
example : (∃ t, e₂.pend.count (PendingOp.staleCheck t 0x40) <
      e₀.pend.count (PendingOp.staleCheck t 0x40)) ∧
    ∃ o₀, e₀.V.heap 0x40 = some o₀ ∧ o₀.1.rc - Layout.rcIncMax ≤ (RelySteps.box (S - 1)).1.rc := by
  rcases IncAdjusts.charged (.tail .refl pass_e) (fun _ _ => Nat.le_refl _) 0x40
    (o := RelySteps.box S) (o' := RelySteps.box (S - 1)) rfl rfl with h | h
  · exact absurd h (by decide)
  · exact h

end Charge

end LeanObjectModelTests.StaleInc
