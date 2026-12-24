/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RefSwapDomDerive
import LeanObjectModelTests.BackedFixture

/-!
# Guarded ref exchanges through the headline builders (IRUN-BUILD-GUARDED)

IRUN-BUILD-2a's and -2b's fixtures (`IRunBuildSwap.lean`,
`IRunBuildMixed.lean`) discharge each exchange's residuals with no
level protecting anything. Here a level does, and its guard does work
on both sides:

* **A guarded take lifts** (`liftsFast`, `liftsMarks`, `runFast`): the
  take of `w` (`0x80`) out of the multi-threaded ref `g` (`0x40`, count
  `-2`) at `Q₀ = Q = {w}`, `w` protected by the active level and by a
  suspended one (`Ψ`), retained by the caller's frame through `g`'s
  slot, which the take drops. The exchange's domain is `SwapReady`,
  asked at every run state at the call state of the discipline
  (`swapReady`), and `hkeep` is discharged there by an actual
  argument: the frame also holds the constructor `r` (`0xC0`) whose
  field is `w`, so `w` is reached from another of the frame's roots
  avoiding `g` at every such state (`avoid`: `r`'s slot is no `stale`
  entry, since `r` is visible and off the deletion list, `staleSource`
  and `Retained.notD`). The run goes through both headline builders,
  `IRun.iLiftsRLe_fast` and `IRun.iLiftsRLe_marks` (it has no mark), and
  to its end (`ILiftsR.run`). `hself` and `hupd` are off their count
  guard (`g` at `-2`), and `hput` off its operation guard (a take).
* **The guard visibly works** (`notReady`, `notReadyDom`): the same heap,
  the frame holding `g` alone (`r` another thread's). At the discipline
  state the call starts from, `w`'s one path from the frame's roots goes
  through `g`'s dropped slot, so `hkeep`'s configuration occurs and
  `SwapReady` is false; so is `SwapReadyDom`, the `_ofDom` builders'
  premise (`SwapReady.of_dom`).
* **`hput` visibly works** (`put_notReady`, `put_notReadyDom`):
  `GetWindow.lean`'s put into the persistent ref `g` (`0x100`) whose slot
  another thread's open get window emptied, at `Q = ⊥`. `τJ` is a state
  at the call state of everything `SwapReady` asks but `hput`
  (`RefSwapDomDerive.put_fails`), so the put is not `SwapReady`. A put
  into a shared ref at a nonpositive count, outside `Q` or inside `Pw`,
  is `SwapReady` only where no state of the discipline at its call state
  has a get window open on it.
-/

namespace LeanObjectModelTests.IRunBuildGuarded

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RefSwapDomDerive (refO cO refs_null writes16 pin mkσ mkσ_at le_held_two
  not_reach_of_no_root)
open LeanObjectModelTests.CallLift (disc_gen)

private abbrev A : AddrProfile := .aarch64_va48

/-- The backed rely step is the discipline's other threads' step, and
keeps allocator backing. -/
theorem hRB {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} : ∀ c p σ σ',
    OtherStepB A Ψ Q hf c p σ σ' → OtherStep A Ψ Q hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ') :=
  fun _ _ _ _ h => ⟨OtherStepPB.toOtherStepP h, OtherStepPB.heapBacked h⟩

/-! ## The world: `g` holding `w`, and `r` whose field is `w` -/

/-- The constructor `r`, multi-threaded at `-1`, with the one field `w`. -/
def rO : Obj := (⟨-1, 16, 1, 0⟩, .ctor [0x80] [])

/-- `g` (`0x40`) holding `w` (`0x80`), and `r` (`0xC0`) whose field is
`w`: `w` at `-2`, its two references `g`'s slot and `r`'s field. -/
def lG : List (Nat × Obj) := [(0x40, refO (-2) 0x80), (0x80, cO (-2)), (0xC0, rO)]

def VG : AllocView := BackedFixture.backedOf lG

def rdG : ByteReader := readerOf lG

/-- The call holds `g` once, the caller's frame (or another thread) `g`
once more and `r`. -/
def κG : RunState := mkσ VG rdG (heldOf [(0x40, 2), (0xC0, 1)])

def sG : CallState := CallState.entry [0x40] VG rdG

def rdG' : ByteReader := writeBytes rdG 0x40 (refO (-2) 0).encode

/-- After the take: `g` null, the call holding `w`. -/
def tG : CallState :=
  ⟨{ sG.view with heap := sG.view.heap.set 0x40 ((refO (-2) 0x80).1, .sealed .ref 16 [0]) }, rdG',
    fun q => sG.held q + (refO (-2) 0x80).2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q,
    sG.raw, sG.resv⟩

/-- What the call protects: `w`. -/
abbrev QG : Nat → Prop := (· = 0x80)

/-- The caller's frame holding `g` and `r`. -/
def hfP : Nat → Nat := fun q => if q = 0x40 ∨ q = 0xC0 then 1 else 0

/-- The caller's frame holding `g` alone. -/
def hfN : Nat → Nat := fun q => if q = 0x40 then 1 else 0

/-- A suspended level with the frame `hf`, protecting `w`. -/
abbrev ΨG (hf : Nat → Nat) : RetPolicy := [(QG, hf)]

theorem heap_cases {c : Nat} {o : Obj} (h : sG.view.heap c = some o) :
    (c = 0x40 ∧ o = refO (-2) 0x80) ∨ (c = 0x80 ∧ o = cO (-2)) ∨ (c = 0xC0 ∧ o = rO) := by
  have hm := mem_of_lookup (l := lG) h
  simp only [lG, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  exact hm

theorem hoG : κG.g.V.heap 0x40 = some (refO (-2) 0x80) := rfl

theorem hbG : tG.view.heap 0x40 = some ((refO (-2) 0x80).1, .sealed .ref 16 [0]) := by
  simp [tG, LeanHeap.set]

/-- **The take is a contract exchange** (`RefSwapEffect` at `.take`):
`g`'s word `w` out, null in, on the atomic path. -/
theorem effG : RefSwapEffect A (fun _ => False) .take sG 0x40 tG :=
  ⟨refO (-2) 0x80, 16, 0x80, 0, rdG', .root (.inl (show 0 < sG.held 0x40 by decide)), rfl, rfl,
    ⟨by decide, rfl⟩, .inl ⟨by decide, .inl rfl⟩, fun q => by rw [refs_null]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

/-- The call's run: the take alone. -/
theorem runG {E : RuntimeEnv A} : IRun E (fun _ => False) sG [.refSwap .take 0x40 tG] tG :=
  .refSwap effG (.nil _)

/-! ## The call's start: of the discipline, laid out, carrying a restart -/

/-- A frame holding `g` retains `w` through `g`'s slot. -/
theorem retained {hf : Nat → Nat} (h40 : 1 ≤ hf 0x40) : StableReach hf κG.g 0x80 :=
  .edge (o := refO (-2) 0x80) (.root h40) rfl (by decide) trivial

theorem disc {hf : Nat → Nat} (h40 : hf 0x40 = 1) (hC0 : hf 0xC0 ≤ 1)
    (hne : ∀ q, q ≠ 0x40 → q ≠ 0xC0 → hf q = 0) : Discipline QG hf κG :=
  disc_gen ⟨globalCount_of_check (l := lG) (by decide), fun _ h => nomatch h⟩
    (le_held_two (by omega) hC0 hne) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact retained (by omega))
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show κG.g.V.heap 0x80 = some (cO (-2)) from rfl) ho
      exact absurd hu (by decide))

theorem discP : Discipline QG hfP κG :=
  disc rfl (by decide) fun q e e' => by simp [hfP, e, e']

theorem discN : Discipline QG hfN κG :=
  disc rfl (by decide) fun q e _ => by simp [hfN, e]

theorem wfG : VG.WF A rdG := BackedFixture.backedOf_wf (by decide) (by decide) (by decide)

theorem laid {hf : Nat → Nat} : κG.Laid A hf := RunState.Laid.of_laid wfG.laid

theorem toks : κG.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;>
    simp [κG, mkσ, VG, BackedFixture.backedOf] at hb

/-- What a restart carries at the start: no global, `w` (of `Q₀`) at a
negative count, every count in range, every object in a block. -/
theorem restart {hf : Nat → Nat} : RestartOK QG hf (fun _ => False) κG sG where
  roots _ h := h.elim
  protect c _ hq o ho := by
    subst hq; obtain rfl := pin (show sG.view.heap 0x80 = some (cO (-2)) from rfl) ho; decide
  ranges c o ho := by
    rcases heap_cases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (unfold RcRange; decide)
  backed := BackedFixture.backedOf_backed _

/-! ## The guarded take lifts -/

/-- **The other path, at every state the domain asks**: at a run state
at the take's call state of the discipline at the frame `hfP`, `w` is
reached from `r`, a root of the frame, by `r`'s field, avoiding `g`.
`r`'s slot is no `stale` entry: the ledger has one only from an object
being deleted or invisible (`staleSource`), and `r`, which the frame
holds, is visible and off the deletion list (`Retained.notD`). -/
theorem avoid {Pw : Nat → Prop} {σ : RunState} (hA : σ.At sG) (hd : DisciplineP QG Pw hfP σ) :
    OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ 0x40) (fun r => 1 ≤ hfP r ∧ r ≠ 0x40) 0x80 := by
  have h0 : σ.g.V.heap 0xC0 = some rO := by rw [hA.view]; rfl
  have hlog : σ.g.logHeap.stable 0xC0 = some rO := by
    simp only [LeanHeap.stable, GState.logHeap]
    split <;> simp [h0, rO, ObjBody.refill, ObjBody.stable]
  have hst : σ.g.L.count (.stale 0xC0 0x80) = 0 := by
    refine Nat.eq_zero_of_not_pos fun hpos => ?_
    have hr : 1 ≤ hfP 0xC0 := by decide
    rcases hd.staleSource 0xC0 0x80 hpos with hD | hV
    · exact Retained.notD hd.inv.1 (fun r => by have := hd.markHeld_le r; omega) (.root hr) hD
    · exact hV (.root (.inl (by omega)))
  exact .edge (o := rO) (.root ⟨by decide, by decide⟩) hlog (by rw [hst]; decide)
    (show (0x80 : Nat) ≠ 0x40 by decide)

/-- **What the guarded take leaves the call** (`SwapReady`), at every run
state at its call state the domain asks: `g` is at `-2`, so `hself` and
`hupd` are off their count guard and `g` is outside `Q₀`; a take is no
put (`hput`); and at each level, both protecting `w` with the frame
`hfP`, `hkeep`'s configuration does not occur, `w` being reached from
`r` avoiding `g` (`avoid`). -/
theorem swapReady :
    SwapReady A (ΨG hfP) QG QG (fun _ => False) hfP (fun _ => False) sG .take 0x40 tG := by
  refine ⟨fun _ h => absurd h (by decide), fun σ hA hd _ _ _ _ => ?_⟩
  have hx : σ.g.V.heap 0x40 = some (refO (-2) 0x80) := by rw [hA.view]; rfl
  refine ⟨fun o _ ho _ h => ?_, (fun _ _ _ _ _ e => nomatch e),
    fun _ _ _ _ _ _ P R hm a _ hP _ _ _ _ _ hav _ => ?_, fun o _ ho _ h => ?_⟩
  · rw [hx] at ho; cases ho; exact absurd h (by decide)
  · have hR : R = hfP ∧ a = 0x80 := by
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact ⟨rfl, hP⟩
      · rw [ΨG, List.mem_singleton] at hm; cases hm; exact ⟨rfl, hP⟩
    obtain ⟨rfl, rfl⟩ := hR
    exact (hav (avoid hA hd)).elim
  · rw [hx] at ho; cases ho; exact absurd h (by decide)

/-- The lift's end: `g` null, the run idle. -/
abbrev FinG : RunState → CallState → Prop := fun τ _ =>
  τ.g.V.heap 0x40 = some ((refO (-2) 0x80).1, .sealed .ref 16 [0]) ∧ τ.g.CallIdle

theorem finG {σ : RunState} (hσ : σ.g.CallIdle) : ∀ τ : RunState, Discipline QG hfP τ → τ.Laid A hfP →
    τ.g.TokensOK → τ.At tG → RestartOK QG hfP (fun _ => False) τ tG → (σ.g.CallIdle → τ.g.CallIdle) →
    FinG τ tG :=
  fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view]; exact hbG, hi hσ⟩

/-- **The guarded take lifts** through the fast-path builder
(`IRun.iLiftsRLe_fast`), from the call's start `κG`, its domain
`swapReady`. -/
theorem liftsFast {E : RuntimeEnv A} :
    ILiftsR A (ΨG hfP) QG QG (fun _ => False) hfP (OtherStepB A (ΨG hfP) QG hfP) (fun _ => False) FinG κG
      sG [.refSwap .take 0x40 tG] :=
  IRun.iLiftsRLe_fast hRB (fun _ h => h) (by decide) (runG (E := E)) trivial ⟨swapReady, trivial⟩
    (finG (GState.callIdle_nil rfl)) (mkσ_at _ _ _) discP laid toks restart
    (fun _ => GState.callIdle_nil rfl)

/-- **The guarded take lifts** through the slow-path builder
(`IRun.iLiftsRLe_marks`) too, the same domain. -/
theorem liftsMarks {E : RuntimeEnv A} :
    ILiftsR A (ΨG hfP) QG QG (fun _ => False) hfP (OtherStepB A (ΨG hfP) QG hfP) (fun _ => False) FinG κG
      sG [.refSwap .take 0x40 tG] :=
  IRun.iLiftsRLe_marks hRB (fun _ h => h) (by decide) (runG (E := E)) trivial ⟨swapReady, trivial⟩
    (finG (GState.callIdle_nil rfl)) (mkσ_at _ _ _) discP laid toks restart
    (fun _ => GState.callIdle_nil rfl)

/-- **The guarded take runs to its end** (`ILiftsR.run`): a run at the
backed rely step to a state at the take's next call state, `g` null,
idle. -/
theorem runFast {E : RuntimeEnv A} :
    ∃ c p τ, GRun (OwnStepM A (ΨG hfP) QG QG hfP) (OtherStepB A (ΨG hfP) QG hfP) c p κG τ ∧
      τ.At tG ∧ FinG τ tG :=
  ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => h) (fun _ h h' => absurd h h')
    (runG (E := E)) (liftsFast (E := E)) (fun _ _ _ => trivial) (mkσ_at _ _ _) discP laid toks

/-! ## Without the other root, the guard refuses the take -/

/-- With the frame holding `g` alone, no root of it but `g` reaches `w`. -/
theorem noAvoid : ¬ OwnedReach κG.g.logHeap.stable κG.g.L (· ≠ 0x40)
    (fun r => 1 ≤ hfN r ∧ r ≠ 0x40) 0x80 :=
  not_reach_of_no_root fun c ⟨h1, h2⟩ => by
    by_cases e : c = 0x40
    · exact h2 e
    · simp [hfN, e] at h1

/-- **The guard refuses the take** (`hkeep`): with the frame holding `g`
alone, at the call's start `κG` (of the discipline, laid out, carrying a
restart, idle) `w` is protected, multi-threaded, retained by the frame
through `g` and not held by it, `g` retained, no path from another of
the frame's roots avoids `g`, none re-enters through `g`'s new null slot,
and `w` is the target of the slot the take drops: `hkeep`'s
configuration occurs, so the take is not `SwapReady`. -/
theorem notReady :
    ¬ SwapReady A (ΨG hfN) QG QG (fun _ => False) hfN (fun _ => False) sG .take 0x40 tG := fun h =>
  (h.2 κG (mkσ_at _ _ _) discN laid toks restart (GState.callIdle_nil rfl)).hkeep _ _ hoG hbG
    (by decide) (fun e => nomatch e) QG hfN List.mem_cons_self 0x80 (cO (-2)) rfl rfl (by decide)
    (retained (by decide)) (by decide) (.root (show 1 ≤ hfN 0x40 by decide)) noAvoid
    (fun ⟨_, _, hlt, _⟩ => by rw [refs_null] at hlt; simp at hlt)
    ⟨0x80, by decide, by decide, .root rfl⟩

/-- Nor is its domain `SwapReadyDom`, the `_ofDom` builders' premise. -/
theorem notReadyDom :
    ¬ SwapReadyDom A (ΨG hfN) QG QG (fun _ => False) hfN (fun _ => False) sG .take 0x40 tG :=
  fun h => notReady (SwapReady.of_dom effG h)

/-! ## A put beside a possible get window: `hput` refuses it -/

section Put

open LeanObjectModelTests.GetWindow
open LeanObjectModelTests.RefSwapDomDerive (put_fails rootsJ)

/-- At `GetWindow.cJ` every object is persistent. -/
theorem cJ_rc {c : Nat} {o : Obj} (h : cJ.view.heap c = some o) : o.1.rc = 0 := by
  rw [show cJ.view.heap = wJ.V.heap from rfl, wJ_heap] at h
  have hm := mem_of_lookup (l := lWI) h
  simp only [lWI, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem toksJ : τJ.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [τJ, wJ, sJ, sI] at hb

/-- What a restart carries at `τJ`: the global `g` persistent and off the
deletion list, every count persistent. -/
theorem restartJ : RestartOK (fun _ => False) hfJ (· = 0x100) τJ cJ where
  roots := rootsJ
  protect _ _ h := h.elim
  ranges _ o ho := by rw [cJ_rc ho]; exact ⟨by decide, by decide⟩
  backed _ _ ho hne := absurd (cJ_rc ho) hne

/-- **`hput` refuses the put into the slot an open get window emptied**:
`τJ` is a state at `cJ` of everything `SwapReady` asks, and `hput`
fails there (`put_fails`). -/
theorem put_notReady :
    ¬ SwapReady A [] (fun _ => False) (fun _ => False) (fun _ => False) hfJ (· = 0x100) cJ .put 0x100 tJ :=
  fun h => put_fails (h.2 τJ put_not_ownRefx.2.1 put_not_ownRefx.2.2.1 put_not_ownRefx.2.2.2.1 toksJ
    restartJ put_not_ownRefx.2.2.2.2.1).hput

theorem put_notReadyDom :
    ¬ SwapReadyDom A [] (fun _ => False) (fun _ => False) (fun _ => False) hfJ (· = 0x100) cJ .put 0x100 tJ :=
  fun h => put_notReady (SwapReady.of_dom putEffect h)

end Put

end LeanObjectModelTests.IRunBuildGuarded
