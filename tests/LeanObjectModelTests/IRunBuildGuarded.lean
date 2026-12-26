/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RefSwapDomDerive
import LeanObjectModelTests.BackedFixture
import LeanObjectModelTests.IRunBuild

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
  avoiding `g` at every such state (`avoid`, by `avoidOf`: a held
  object's slot is no `stale` entry, `staleFree`, by
  `DisciplineP.noStale`). The run goes through both headline builders,
  `IRun.iLiftsRLe_fast` and `IRun.iLiftsRLe_marks` (it has no mark), and
  to its end (`ILiftsR.run`). For this take, `hself` and `hupd` are off
  their count guard (`g` at `-2`) and `hput` off its operation guard.
* **The guard visibly works** (`notReady`, `notReadyDom`): the same heap,
  the frame holding `g` alone (`r` another thread's). At the discipline
  state the call starts from, `w`'s one path from the frame's roots goes
  through `g`'s dropped slot, so `hkeep`'s configuration occurs and
  `SwapReady` is false; so is `SwapReadyDom`, the `_ofDom` builders'
  premise (`SwapReady.of_dom`).
* **A guarded store lifts, by `hupd`** (`liftsFastU`, `liftsMarksU`,
  `runFastU`): the scalar `3` swapped into the single-threaded ref `g`
  (`0x100`, count 1) that `p` (`0x40`) holds, dropping `g`'s slot to the
  protected `w` (`0x180`). `g` is not exclusive at every state (`p`'s
  slot, no `stale` entry from the held `p`: `updGuardsU`), so `hupd` asks
  at every state that `w` keep a stable path: the frame's constructor `r`
  (`0x1C0`) reaches it avoiding `g` (`avoidU`). With the frame holding
  `p` alone, `hupd`'s configuration occurs at the call's start, and the
  store is neither `SwapReady` nor `SwapReadyDom` (`notReadyU`,
  `notReadyDomU`).
* **A self-store lifts, by `hself`** (`liftsFastS`, `liftsMarksS`,
  `runFastS`): the single-threaded ref `x` (`0x40`) swapped into its own
  slot, the frame holding nothing of `x`, the call no more of `x` than the
  new body (`selfGuards`), `w` (`0xC0`) protected by the active level and
  a suspended one. At every state, the constructor `a` (`0x80`), which `x`
  holds and whose field is `x`, is reached by the call and owns its edge
  to `x` (`selfEdge`), so `hself` has content and needs no impossibility
  theorem. At the call's start `hupd`'s outer guards hold too (`x` at a
  positive count, not exclusive), but its retention case is refuted
  without content: `w` is a root of the frame, so it is reached avoiding
  `x` from it.
* **Without an owning edge, the guard refuses a self-store**
  (`notReadySN`, `notReadyDomSN`): REFSWAPDOM-DERIVE's put of the
  single-threaded null ref `x` into its own slot, the call's only
  reference, the frame none, no other object: `hself` fails at the call's
  start.
* **A guarded put lifts, by `hput`** (`liftsFastP`, `liftsMarksP`,
  `runFastP`): the scalar `3` put into the multi-threaded null ref `x`
  (`0x40`, count `-1`), held only by the call and by no slot, `w`
  (`0x80`) protected. `x` is at a nonpositive count, shared, outside `Q`
  (`putGuards`), so `hput` asks at every state for no get window on `x`
  (`noWindowP`): no object has a slot to `x` to lend through, `x` is not
  persistent, and a reference parked to `x` beside the call's one is
  excluded (`DisciplineP.parked_not_exhausts`).
* **`hput` visibly works** (`put_notReady`, `put_notReadyDom`):
  `GetWindow.lean`'s put into the persistent ref `g` (`0x100`) whose slot
  another thread's open get window emptied, at `Q = ⊥`. `τJ` is a state
  at the call state of everything `SwapReady` asks but `hput`
  (`GetWindow.put_not_ownRefx`, `toksJ`, `restartJ`), and `hput` fails
  there (`RefSwapDomDerive.put_fails`), so the put is not `SwapReady`. A put
  into a shared ref at a nonpositive count, outside `Q` or inside `Pw`,
  is `SwapReady` only where no state `SwapReady` asks about (at its call
  state, of the discipline, laid out, with well-formed tokens, carrying
  `RestartOK`, idle) has a get window open on it.

So `hput` is discharged with content where the discipline itself excludes
a window on the target (`noWindowP`). A put whose target can carry a get
window at some such state is not `SwapReady`, even where the run itself
reaches no such state. That case includes those take/put pairs of
compiled `ST.Ref.modify` and `modifyGet` whose put's call state admits a
get window on the ref at some such state (a persistent ref, say, as at
`τJ`). Where the put's call state admits none, `hput` is discharged as at
`PutOK`'s put (a take of a scalar from a ref like `x`, null at `-1` after
it, the call's one reference, no slot to it, leaves a call state like
`sP`); the pair's take, and the put's other
residuals, still need their own `SwapReady`. The headline builders
cannot lift a run with a window-admitting put, since they ask `SwapReady`
at each exchange; extending or replacing them to cover it is open.
-/

namespace LeanObjectModelTests.IRunBuildGuarded

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RefSwapDomDerive (refO cO pO refs_null refs_3 refs_self writes16 pin mkσ mkσ_at
  le_held_two reach_within not_reach_of_no_root)
open LeanObjectModelTests.CallLift (disc_gen disc_of argRefs_le argRefs_ne single_heap)

private abbrev A : AddrProfile := .aarch64_va48

/-- The backed rely step is the discipline's other threads' step, and
keeps allocator backing. -/
theorem hRB {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} : ∀ c p σ σ',
    OtherStepB A Ψ Q hf c p σ σ' → OtherStep A Ψ Q hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ') :=
  fun _ _ _ _ h => ⟨OtherStepPB.toOtherStepP h, OtherStepPB.heapBacked h⟩

/-- **A fixture's start has well-formed tokens**: `mkσ` starts with no
token, and `backedOf` has no pending block (`IRunBuild.toks`). -/
theorem toks_backed (l : List (Nat × Obj)) (held : Nat → Nat) :
    (mkσ (BackedFixture.backedOf l) (readerOf l) held).g.TokensOK :=
  IRunBuild.toks _ rfl rfl rfl

/-- **The two levels of a fixture**: the active one and a suspended one
with the same frame and protected set `(· = a₀)`. -/
theorem mem_two_levels {hf R : Nat → Nat} {a₀ a : Nat} {P : Nat → Prop}
    (hm : (P, R) ∈ (((· = a₀) : Nat → Prop), hf) :: [(((· = a₀) : Nat → Prop), hf)]) (hP : P a) :
    R = hf ∧ a = a₀ := by
  rcases List.mem_cons.mp hm with e | hm
  · cases e; exact ⟨rfl, hP⟩
  · rw [List.mem_singleton] at hm; cases hm; exact ⟨rfl, hP⟩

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

theorem toks : κG.g.TokensOK := toks_backed _ _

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

/-- **A reference the call or its frame holds is no `stale` source**, at
every state of the discipline: the ledger has a `stale` entry only from
an object being deleted or invisible (`staleSource`), and a held object
is visible and, being held, off the deletion list
(`DisciplineP.noStale`). -/
theorem staleFree {Q Pw : Nat → Prop} {hf : Nat → Nat} {σ : RunState} (hd : DisciplineP Q Pw hf σ)
    {r : Nat} (hr : 0 < σ.mine r + hf r) (a : Nat) : σ.g.L.count (.stale r a) = 0 :=
  hd.noStale (.root (.inl hr)) a

/-- **Another root's path, at every state of the discipline**: a
constructor `r` the frame holds, whose one field is `a`, reaches `a` by
an owning stable edge avoiding `x` (`r`'s slot no `stale` entry,
`staleFree`; a constructor no get window refills, nor `stable` changes). -/
theorem avoidOf {Q Pw : Nat → Prop} {hf : Nat → Nat} {σ : RunState} {x r a : Nat} {h : ObjHdr}
    (hd : DisciplineP Q Pw hf σ) (hr : 1 ≤ hf r) (hrx : r ≠ x) (hax : a ≠ x)
    (h0 : σ.g.V.heap r = some (h, .ctor [a] [])) (hc : 0 < (ObjBody.ctor [a] []).refs.count a) :
    OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ hf r ∧ r ≠ x) a := by
  have hlog : σ.g.logHeap.stable r = some (h, .ctor [a] []) := by
    simp only [LeanHeap.stable, GState.logHeap]
    split <;> simp [h0, ObjBody.refill, ObjBody.stable]
  have hst := staleFree hd (r := r) (by omega) a
  exact .edge (o := (h, .ctor [a] [])) (.root ⟨hr, hrx⟩) hlog (by rw [hst]; exact hc) hax

/-- **The other path, at every state the domain asks**: at a run state
at the take's call state of the discipline at the frame `hfP`, `w` is
reached from `r`, a root of the frame, by `r`'s field, avoiding `g`
(`avoidOf`). -/
theorem avoid {Pw : Nat → Prop} {σ : RunState} (hA : σ.At sG) (hd : DisciplineP QG Pw hfP σ) :
    OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ 0x40) (fun r => 1 ≤ hfP r ∧ r ≠ 0x40) 0x80 :=
  avoidOf hd (r := 0xC0) (by decide) (by decide) (by decide) (by rw [hA.view]; rfl) (by decide)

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
  · obtain ⟨rfl, rfl⟩ := mem_two_levels hm hP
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

/-! ## A guarded store into a single-threaded ref lifts (`hupd`)

`p` (`0x40`, the call's and its frame's, count 2) holds the
single-threaded ref `g` (`0x100`, count 1), which holds `w` (`0x180`,
multi-threaded at `-2`); the constructor `r` (`0x1C0`) has the field
`w`. The call swaps the scalar `3` into `g`, dropping `g`'s slot to `w`.
`w` is protected by the active level and a suspended one. `g` is at a
positive count and not exclusive (`p`'s slot), so `hupd` asks, at every
state, that `w` not be left retained by no stable path: with the frame
holding `r` as well, `w` is reached from `r` avoiding `g` at every such
state (`avoidU`, by `avoidOf`); with the frame holding `p` alone, `hupd`'s
configuration occurs at the call's start (`notReadyU`). -/

section Upd

/-- REFSWAPDOM-DERIVE's `hupd` heap (`RefSwapDomDerive.lUP`), here in a
backed view. -/
abbrev lU : List (Nat × Obj) := RefSwapDomDerive.lUP

def VU : AllocView := BackedFixture.backedOf lU

def rdU : ByteReader := readerOf lU

def κU : RunState := mkσ VU rdU (heldOf [(0x40, 2), (0x1C0, 1)])

def sU : CallState := CallState.entry [0x40] VU rdU

def rdU' : ByteReader := writeBytes rdU 0x100 (refO 1 3).encode

/-- After the store of the scalar `3` into `g`: the call holding `w`. -/
def tU : CallState :=
  ⟨{ sU.view with heap := sU.view.heap.set 0x100 ((refO 1 0x180).1, .sealed .ref 16 [3]) }, rdU',
    fun q => sU.held q + (refO 1 0x180).2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    sU.raw, sU.resv⟩

/-- What the call protects: `w`. -/
abbrev QU : Nat → Prop := (· = 0x180)

/-- The caller's frame holding `p` and `r`. -/
def hfUP : Nat → Nat := fun q => if q = 0x40 ∨ q = 0x1C0 then 1 else 0

/-- The caller's frame holding `p` alone. -/
def hfUN : Nat → Nat := fun q => if q = 0x40 then 1 else 0

/-- A suspended level with the frame `hf`, protecting `w`. -/
abbrev ΨU (hf : Nat → Nat) : RetPolicy := [(QU, hf)]

theorem heap_casesU {c : Nat} {o : Obj} (h : sU.view.heap c = some o) :
    (c = 0x40 ∧ o = refO 2 0x100) ∨ (c = 0x100 ∧ o = refO 1 0x180) ∨ (c = 0x180 ∧ o = cO (-2)) ∨
      (c = 0x1C0 ∧ o = pO 0x180) := by
  have hm := mem_of_lookup (l := lU) h
  simp only [lU, RefSwapDomDerive.lUP, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  exact hm

theorem hoU : κU.g.V.heap 0x100 = some (refO 1 0x180) := rfl

theorem hbU : tU.view.heap 0x100 = some ((refO 1 0x180).1, .sealed .ref 16 [3]) := by
  simp [tU, LeanHeap.set]

/-- **The store is a contract exchange** (`RefSwapEffect` at `.swap`):
`g`, read through `p`'s slot, its word `w` out, the scalar `3` in. -/
theorem effU : RefSwapEffect A (fun _ => False) .swap sU 0x100 tU :=
  ⟨refO 1 0x180, 16, 0x180, 3, rdU',
    .edge (o := refO 2 0x100) (.root (.inl (show 0 < sU.held 0x40 by decide))) rfl (by decide),
    rfl, rfl, ⟨by decide, by decide⟩, .inr (by decide), fun q => by rw [refs_3]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem runU {E : RuntimeEnv A} : IRun E (fun _ => False) sU [.refSwap .swap 0x100 tU] tU :=
  .refSwap effU (.nil _)

/-- A frame holding `p` retains `g` through `p`'s slot. -/
theorem retainedUg {hf : Nat → Nat} (h40 : 1 ≤ hf 0x40) : StableReach hf κU.g 0x100 :=
  .edge (o := refO 2 0x100) (.root h40) rfl (by decide) trivial

/-- A frame holding `p` retains `w` through `p`'s and `g`'s slots. -/
theorem retainedU {hf : Nat → Nat} (h40 : 1 ≤ hf 0x40) : StableReach hf κU.g 0x180 :=
  .edge (o := refO 1 0x180) (retainedUg h40) rfl (by decide) trivial

/-- The active level protects `w`, retained by its frame (`p`'s and
`g`'s slots). The frame is concrete: `p`, `g` and `r` are single-threaded,
so `RunState.threadLocal_of_ofList` checks the frame's reach. -/
theorem discUP : Discipline QU hfUP κU :=
  disc_gen ⟨globalCount_of_check (l := lU) (by decide), fun _ h => nomatch h⟩
    (le_held_two (by decide) (by decide) fun q e e' => by simp [hfUP, e, e'])
    rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact retainedU (by decide))
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show κU.g.V.heap 0x180 = some (cO (-2)) from rfl) ho
      exact absurd hu (by decide))

theorem discUN : Discipline QU hfUN κU :=
  disc_gen ⟨globalCount_of_check (l := lU) (by decide), fun _ h => nomatch h⟩
    (le_held_two (by decide) (by decide) fun q e _ => by simp [hfUN, e])
    rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact retainedU (by decide))
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show κU.g.V.heap 0x180 = some (cO (-2)) from rfl) ho
      exact absurd hu (by decide))

theorem wfU : VU.WF A rdU := BackedFixture.backedOf_wf (by decide) (by decide) (by decide)

theorem laidU {hf : Nat → Nat} : κU.Laid A hf := RunState.Laid.of_laid wfU.laid

theorem toksU : κU.g.TokensOK := toks_backed _ _

theorem restartU {hf : Nat → Nat} : RestartOK QU hf (fun _ => False) κU sU where
  roots _ h := h.elim
  protect c _ hq o ho := by
    subst hq; obtain rfl := pin (show sU.view.heap 0x180 = some (cO (-2)) from rfl) ho; decide
  ranges c o ho := by
    rcases heap_casesU ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (unfold RcRange; decide)
  backed := BackedFixture.backedOf_backed _

/-- **The other path, at every state the domain asks**: `w` reached from
`r`, a root of the frame `hfUP`, by `r`'s field, avoiding `g`. -/
theorem avoidU {Pw : Nat → Prop} {σ : RunState} (hA : σ.At sU) (hd : DisciplineP QU Pw hfUP σ) :
    OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ 0x100) (fun r => 1 ≤ hfUP r ∧ r ≠ 0x100) 0x180 :=
  avoidOf hd (r := 0x1C0) (by decide) (by decide) (by decide) (by rw [hA.view]; rfl) (by decide)

/-- **`hupd`'s outer guard holds at every state the domain asks**: `g` is
not exclusive, `p`'s slot to it no `stale` entry (`staleFree`, `p` held
by the call). So `hupd` is asked with content there. -/
theorem updGuardsU {Pw : Nat → Prop} {σ : RunState} (hA : σ.At sU) (hd : DisciplineP QU Pw hfUP σ) :
    ¬ (hfUP 0x100 = 0 ∧ ∀ z oz, σ.g.V.heap z = some oz →
      oz.2.stable.refs.count 0x100 ≤ σ.g.L.count (.stale z 0x100)) := fun ⟨_, h⟩ => by
  have hp : σ.g.V.heap 0x40 = some (refO 2 0x100) := by rw [hA.view]; rfl
  have h0 : 0 < σ.mine 0x40 + hfUP 0x40 := by rw [hA.mine]; decide
  have := h 0x40 _ hp
  rw [staleFree hd h0] at this
  exact absurd this (by decide)

/-- **What the guarded store leaves the call**, at every state the
domain asks: `hupd`, by an actual argument (`avoidU`); `hself` off the
new body (the scalar `3`, no reference to `g`), `hput` off the operation,
`hkeep` off the count (`g` at `1`). -/
theorem swapReadyU :
    SwapReady A (ΨU hfUP) QU QU (fun _ => False) hfUP (fun _ => False) sU .swap 0x100 tU := by
  refine ⟨fun _ h => absurd h (by decide), fun σ hA hd _ _ _ _ => ?_⟩
  have hx : σ.g.V.heap 0x100 = some (refO 1 0x180) := by rw [hA.view]; rfl
  refine ⟨fun o b ho hb _ hc => ?_, (fun _ _ _ _ _ e => nomatch e), fun o _ ho _ h => ?_,
    fun _ _ _ _ _ _ P R hm _ a _ hP _ _ _ _ _ hav _ => ?_⟩
  · rw [hx] at ho; cases ho; rw [hbU] at hb; cases hb; rw [refs_3] at hc; simp at hc
  · rw [hx] at ho; cases ho; exact absurd h (by decide)
  · obtain ⟨rfl, rfl⟩ := mem_two_levels hm hP
    exact (hav (avoidU hA hd)).elim

/-- The lift's end: `g` holding the scalar, the run idle. -/
abbrev FinU : RunState → CallState → Prop := fun τ _ =>
  τ.g.V.heap 0x100 = some ((refO 1 0x180).1, .sealed .ref 16 [3]) ∧ τ.g.CallIdle

theorem finU {σ : RunState} (hσ : σ.g.CallIdle) : ∀ τ : RunState, Discipline QU hfUP τ →
    τ.Laid A hfUP → τ.g.TokensOK → τ.At tU → RestartOK QU hfUP (fun _ => False) τ tU →
    (σ.g.CallIdle → τ.g.CallIdle) → FinU τ tU :=
  fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view]; exact hbU, hi hσ⟩

/-- **The guarded store lifts** through the fast-path builder. -/
theorem liftsFastU {E : RuntimeEnv A} :
    ILiftsR A (ΨU hfUP) QU QU (fun _ => False) hfUP (OtherStepB A (ΨU hfUP) QU hfUP) (fun _ => False)
      FinU κU sU [.refSwap .swap 0x100 tU] :=
  IRun.iLiftsRLe_fast hRB (fun _ h => h) (by decide) (runU (E := E)) trivial ⟨swapReadyU, trivial⟩
    (finU (GState.callIdle_nil rfl)) (mkσ_at _ _ _) discUP laidU toksU restartU
    (fun _ => GState.callIdle_nil rfl)

/-- **The guarded store lifts** through the slow-path builder too. -/
theorem liftsMarksU {E : RuntimeEnv A} :
    ILiftsR A (ΨU hfUP) QU QU (fun _ => False) hfUP (OtherStepB A (ΨU hfUP) QU hfUP) (fun _ => False)
      FinU κU sU [.refSwap .swap 0x100 tU] :=
  IRun.iLiftsRLe_marks hRB (fun _ h => h) (by decide) (runU (E := E)) trivial ⟨swapReadyU, trivial⟩
    (finU (GState.callIdle_nil rfl)) (mkσ_at _ _ _) discUP laidU toksU restartU
    (fun _ => GState.callIdle_nil rfl)

/-- **The guarded store runs to its end** (`ILiftsR.run`). -/
theorem runFastU {E : RuntimeEnv A} :
    ∃ c p τ, GRun (OwnStepM A (ΨU hfUP) QU QU hfUP) (OtherStepB A (ΨU hfUP) QU hfUP) c p κU τ ∧
      τ.At tU ∧ FinU τ tU :=
  ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => h) (fun _ h h' => absurd h h')
    (runU (E := E)) (liftsFastU (E := E)) (fun _ _ _ => trivial) (mkσ_at _ _ _) discUP laidU toksU

/-- With the frame holding `p` alone, `w` is reached from no root of it
avoiding `g`: `p`'s one slot is to `g`. -/
theorem noAvoidU : ¬ OwnedReach κU.g.logHeap.stable κU.g.L (· ≠ 0x100)
    (fun r => 1 ≤ hfUN r ∧ r ≠ 0x100) 0x180 := fun h => by
  have := reach_within (S := (· = 0x40))
    (fun c ⟨hc, _⟩ => by
      by_cases e : c = 0x40
      · exact e
      · simp [hfUN, e] at hc)
    (fun y c o hy ho hlt hp => by
      subst hy
      have e : κU.g.logHeap.stable 0x40 = some (refO 2 0x100) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [show (refO 2 0x100).2.refs = [0x100] by decide] at hlt
      exact absurd (List.mem_singleton.mp (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)))
        hp) h
  exact absurd this (by decide)

/-- **The guard refuses the store** (`hupd`): with the frame holding `p`
alone, at the call's start `κU`, `g` is at a positive count and not
exclusive (`p`'s slot), `w` protected, multi-threaded, retained through
`p` and `g`, not held by the frame, `g` retained, no path from another
root avoids `g`, none re-enters through the scalar, and `w` is the
target of the slot the store drops: `hupd`'s configuration occurs, so
the store is not `SwapReady`. -/
theorem notReadyU :
    ¬ SwapReady A (ΨU hfUN) QU QU (fun _ => False) hfUN (fun _ => False) sU .swap 0x100 tU := fun h =>
  (h.2 κU (mkσ_at _ _ _) discUN laidU toksU restartU (GState.callIdle_nil rfl)).hupd _ _ hoU hbU
    (by decide) (fun ⟨_, h⟩ => absurd (h 0x40 (refO 2 0x100) rfl) (by decide)) QU hfUN
    List.mem_cons_self (Nat.le_refl _) 0x180 (cO (-2)) rfl rfl (by decide) (retainedU (by decide))
    (by decide) (retainedUg (by decide)) noAvoidU
    (fun ⟨_, _, hlt, _⟩ => by rw [refs_3] at hlt; simp at hlt)
    ⟨0x180, by decide, by decide, .root rfl⟩

theorem notReadyDomU :
    ¬ SwapReadyDom A (ΨU hfUN) QU QU (fun _ => False) hfUN (fun _ => False) sU .swap 0x100 tU :=
  fun h => notReadyU (SwapReady.of_dom effU h)

end Upd

/-- The call's reference to `0x40` and a frame holding none of it and at
most `r` once, within `0x40` and `r` held once each. -/
theorem le_held_one {hf : Nat → Nat} {r : Nat} (h40 : hf 0x40 = 0) (hrr : hf r ≤ 1)
    (hne : ∀ q, q ≠ 0x40 → q ≠ r → hf q = 0) (q : Nat) :
    argRefs [0x40] q + hf q ≤ heldOf [(0x40, 1), (r, 1)] q := by
  by_cases e : q = 0x40
  · subst e; have : argRefs [0x40] 0x40 = 1 := by decide
    rw [this, h40]; simp [heldOf]
  · rw [argRefs_ne e]
    by_cases e' : q = r
    · subst e'; have hb : (q == 0x40) = false := beq_false_of_ne e
      simp [heldOf, List.lookup, hb]; omega
    · rw [hne q e e']; exact Nat.zero_le _

/-! ## A self-store authorized by an owning edge lifts (`hself`)

The single-threaded ref `x` (`0x40`, count 2, the call's once) holds the
constructor `a` (`0x80`, count 1), whose field is `x`; the frame holds
the protected `w` (`0xC0`, multi-threaded at `-1`) and nothing of `x`.
The call swaps `x` into its own slot: the new body refers to `x`, the
call holds no more of `x` than the new body, and the frame none of it,
so `hself` asks, at every state, for a `z ≠ x` the call reaches with an
owning edge to `x`. `a` is one at every such state (`selfEdge`): reached
from the call's `x` by `x`'s slot (a held object has no `stale` slot,
`staleFree`), and owning its field's edge
(`DisciplineP.ownsEdge_of_callAccessible`). So `hself` has content and
needs no impossibility theorem. `hupd` is asked too (`x` at a positive
count; at the call's start not exclusive, by `a`'s field), but its
retention case is refuted without content: `w` is a root of the frame. -/

section Self

def lS : List (Nat × Obj) := [(0x40, refO 2 0x80), (0x80, pO 0x40), (0xC0, cO (-1))]

def VS : AllocView := BackedFixture.backedOf lS

def rdS : ByteReader := readerOf lS

def κS : RunState := mkσ VS rdS (heldOf [(0x40, 1), (0xC0, 1)])

def sS : CallState := CallState.entry [0x40] VS rdS

def rdS' : ByteReader := writeBytes rdS 0x40 (refO 2 0x40).encode

/-- After the swap storing `x` into its own slot: the call holding `a`,
not `x`. -/
def tS : CallState :=
  ⟨{ sS.view with heap := sS.view.heap.set 0x40 ((refO 2 0x80).1, .sealed .ref 16 [0x40]) }, rdS',
    fun q => sS.held q + (refO 2 0x80).2.refs.count q - (ObjBody.sealed .ref 16 [0x40]).refs.count q,
    sS.raw, sS.resv⟩

/-- What the call protects: `w`. -/
abbrev QS : Nat → Prop := (· = 0xC0)

/-- The caller's frame holding `w`, nothing of `x`. -/
def hfS : Nat → Nat := fun q => if q = 0xC0 then 1 else 0

/-- A suspended level with the frame `hfS`, protecting `w`. -/
abbrev ΨS : RetPolicy := [(QS, hfS)]

theorem heap_casesS {c : Nat} {o : Obj} (h : sS.view.heap c = some o) :
    (c = 0x40 ∧ o = refO 2 0x80) ∨ (c = 0x80 ∧ o = pO 0x40) ∨ (c = 0xC0 ∧ o = cO (-1)) := by
  have hm := mem_of_lookup (l := lS) h
  simp only [lS, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  exact hm

theorem hbS : tS.view.heap 0x40 = some ((refO 2 0x80).1, .sealed .ref 16 [0x40]) := by
  simp [tS, LeanHeap.set]

theorem effS : RefSwapEffect A (fun _ => False) .swap sS 0x40 tS :=
  ⟨refO 2 0x80, 16, 0x80, 0x40, rdS', .root (.inl (show 0 < sS.held 0x40 by decide)), rfl, rfl,
    ⟨by decide, by decide⟩, .inr (by decide), fun q => by
      show (ObjBody.sealed .ref 16 [0x40]).refs.count q ≤ argRefs [0x40] q
      rw [refs_self]
      by_cases e : q = 0x40
      · subst e; decide
      · simp [Ne.symm e],
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem runS {E : RuntimeEnv A} : IRun E (fun _ => False) sS [.refSwap .swap 0x40 tS] tS :=
  .refSwap effS (.nil _)

theorem discS : Discipline QS hfS κS :=
  disc_gen ⟨globalCount_of_check (l := lS) (by decide), fun _ h => nomatch h⟩
    (le_held_one (by decide) (by decide) fun q e e' => by simp [hfS, e'])
    rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact .root (show 1 ≤ hfS 0xC0 by decide))
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show κS.g.V.heap 0xC0 = some (cO (-1)) from rfl) ho
      exact absurd hu (by decide))

theorem wfS : VS.WF A rdS := BackedFixture.backedOf_wf (by decide) (by decide) (by decide)

theorem laidS : κS.Laid A hfS := RunState.Laid.of_laid wfS.laid

theorem toksS : κS.g.TokensOK := toks_backed _ _

theorem restartS : RestartOK QS hfS (fun _ => False) κS sS where
  roots _ h := h.elim
  protect c _ hq o ho := by
    subst hq; obtain rfl := pin (show sS.view.heap 0xC0 = some (cO (-1)) from rfl) ho; decide
  ranges c o ho := by
    rcases heap_casesS ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (unfold RcRange; decide)
  backed := BackedFixture.backedOf_backed _

/-- **The owning edge, at every state the domain asks**: `a` is reached
from the call's `x` by `x`'s slot, and owns its field's edge to `x`. -/
theorem selfEdge {Pw : Nat → Prop} {σ : RunState} (hA : σ.At sS) (hd : DisciplineP QS Pw hfS σ) :
    CallAccessible hfS σ 0x80 ∧ σ.g.OwnsEdge 0x80 0x40 := by
  have hx : σ.g.V.heap 0x40 = some (refO 2 0x80) := by rw [hA.view]; rfl
  have ha : σ.g.V.heap 0x80 = some (pO 0x40) := by rw [hA.view]; rfl
  have h0 : 0 < σ.mine 0x40 + hfS 0x40 := by rw [hA.mine]; decide
  have hacc : CallAccessible hfS σ 0x80 :=
    .edge (o := refO 2 0x80) (.root (.inl h0)) hx (by rw [staleFree hd h0]; decide) trivial
  exact ⟨hacc, hd.ownsEdge_of_callAccessible hacc ha (by decide)⟩

/-- **What the self-store leaves the call**, at every state the domain
asks: `hself` by the owning edge (`selfEdge`); `hupd` by `w` being a
root of the frame, reached avoiding `x` from itself; `hput` off the
operation, `hkeep` off the count. -/
theorem swapReadyS : SwapReady A ΨS QS QS (fun _ => False) hfS (fun _ => False) sS .swap 0x40 tS := by
  refine ⟨fun _ h => absurd h (by decide), fun σ hA hd _ _ _ _ => ?_⟩
  have hx : σ.g.V.heap 0x40 = some (refO 2 0x80) := by rw [hA.view]; rfl
  refine ⟨fun _ _ _ _ _ _ _ _ => ⟨0x80, by decide, selfEdge hA hd⟩, (fun _ _ _ _ _ e => nomatch e),
    fun o _ ho _ h => ?_, fun _ _ _ _ _ _ P R hm _ a _ hP _ _ _ _ _ hav _ => ?_⟩
  · rw [hx] at ho; cases ho; exact absurd h (by decide)
  · obtain ⟨rfl, rfl⟩ := mem_two_levels hm hP
    exact (hav (.root (show 1 ≤ hfS 0xC0 ∧ (0xC0 : Nat) ≠ 0x40 by decide))).elim

/-- **`hself`'s guards hold at the swap**, so the residual is asked with
content: `x` at a positive count, the new body a reference to `x`, the
call holding no more of `x` than it, the frame none. -/
theorem selfGuards :
    0 < (refO 2 0x80).1.rc ∧ 0 < (ObjBody.sealed .ref 16 [0x40]).refs.count 0x40 ∧
      sS.held 0x40 ≤ (ObjBody.sealed .ref 16 [0x40]).refs.count 0x40 ∧ hfS 0x40 = 0 := by
  decide

/-- The lift's end: `x` holding itself, the run idle. -/
abbrev FinS : RunState → CallState → Prop := fun τ _ =>
  τ.g.V.heap 0x40 = some ((refO 2 0x80).1, .sealed .ref 16 [0x40]) ∧ τ.g.CallIdle

theorem finS {σ : RunState} (hσ : σ.g.CallIdle) : ∀ τ : RunState, Discipline QS hfS τ →
    τ.Laid A hfS → τ.g.TokensOK → τ.At tS → RestartOK QS hfS (fun _ => False) τ tS →
    (σ.g.CallIdle → τ.g.CallIdle) → FinS τ tS :=
  fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view]; exact hbS, hi hσ⟩

/-- **The self-store lifts** through the fast-path builder. -/
theorem liftsFastS {E : RuntimeEnv A} :
    ILiftsR A ΨS QS QS (fun _ => False) hfS (OtherStepB A ΨS QS hfS) (fun _ => False) FinS κS sS
      [.refSwap .swap 0x40 tS] :=
  IRun.iLiftsRLe_fast hRB (fun _ h => h) (by decide) (runS (E := E)) trivial ⟨swapReadyS, trivial⟩
    (finS (GState.callIdle_nil rfl)) (mkσ_at _ _ _) discS laidS toksS restartS
    (fun _ => GState.callIdle_nil rfl)

/-- **The self-store lifts** through the slow-path builder too. -/
theorem liftsMarksS {E : RuntimeEnv A} :
    ILiftsR A ΨS QS QS (fun _ => False) hfS (OtherStepB A ΨS QS hfS) (fun _ => False) FinS κS sS
      [.refSwap .swap 0x40 tS] :=
  IRun.iLiftsRLe_marks hRB (fun _ h => h) (by decide) (runS (E := E)) trivial ⟨swapReadyS, trivial⟩
    (finS (GState.callIdle_nil rfl)) (mkσ_at _ _ _) discS laidS toksS restartS
    (fun _ => GState.callIdle_nil rfl)

/-- **The self-store runs to its end** (`ILiftsR.run`). -/
theorem runFastS {E : RuntimeEnv A} :
    ∃ c p τ, GRun (OwnStepM A ΨS QS QS hfS) (OtherStepB A ΨS QS hfS) c p κS τ ∧ τ.At tS ∧ FinS τ tS :=
  ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => h) (fun _ h h' => absurd h h')
    (runS (E := E)) (liftsFastS (E := E)) (fun _ _ _ => trivial) (mkσ_at _ _ _) discS laidS toksS

end Self

/-! ## Without an owning edge, the guard refuses a self-store

REFSWAPDOM-DERIVE's self-put (`RefSwapDomDerive.lS`): the single-threaded
ref `x` (`0x40`, count 1, null), the call's one reference to it, stored
into its own slot. The store takes in the call's only reference, the
frame holds none, and no other object exists to own an edge to `x`: at
the call's start `hself` fails, so the put is neither `SwapReady` nor
`SwapReadyDom`. -/

section SelfNeg

abbrev lSN : List (Nat × Obj) := RefSwapDomDerive.lS

def VSN : AllocView := BackedFixture.backedOf lSN

def rdSN : ByteReader := readerOf lSN

def κSN : RunState := mkσ VSN rdSN (heldOf [(0x40, 1)])

def sSN : CallState := CallState.entry [0x40] VSN rdSN

def rdSN' : ByteReader := writeBytes rdSN 0x40 (refO 1 0x40).encode

def tSN : CallState :=
  ⟨{ sSN.view with heap := sSN.view.heap.set 0x40 ((refO 1 0).1, .sealed .ref 16 [0x40]) }, rdSN',
    fun q => sSN.held q + (refO 1 0).2.refs.count q - (ObjBody.sealed .ref 16 [0x40]).refs.count q,
    sSN.raw, sSN.resv⟩

theorem hbSN : tSN.view.heap 0x40 = some ((refO 1 0).1, .sealed .ref 16 [0x40]) := by
  simp [tSN, LeanHeap.set]

theorem effSN : RefSwapEffect A (fun _ => False) .put sSN 0x40 tSN :=
  ⟨refO 1 0, 16, 0, 0x40, rdSN', .root (.inl (show 0 < sSN.held 0x40 by decide)), rfl, rfl,
    ⟨rfl, by decide⟩, .inr (by decide), fun q => by
      show (ObjBody.sealed .ref 16 [0x40]).refs.count q ≤ argRefs [0x40] q
      rw [refs_self]
      by_cases e : q = 0x40
      · subst e; decide
      · simp [Ne.symm e],
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem discSN : Discipline (fun _ => False) (fun _ => 0) κSN :=
  disc_of ⟨globalCount_of_check (l := lSN) (by decide), fun _ h => nomatch h⟩
    (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem wfSN : VSN.WF A rdSN := BackedFixture.backedOf_wf (by decide) (by decide) (by decide)

theorem toksSN : κSN.g.TokensOK := toks_backed _ _

theorem restartSN : RestartOK (fun _ => False) (fun _ => 0) (fun _ => False) κSN sSN where
  roots _ h := h.elim
  protect _ _ h := h.elim
  ranges c o ho := by
    obtain ⟨-, rfl⟩ := single_heap ho
    unfold RcRange; decide
  backed := BackedFixture.backedOf_backed _

/-- **The guard refuses the self-store** (`hself`): at the call's start
`κSN`, `x` is at a positive count, the new body refers to `x`, the call
holds no more of `x` than it and the frame none, and no `z ≠ x` exists
to own an edge to `x`. -/
theorem notReadySN :
    ¬ SwapReady A [] (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => False)
      sSN .put 0x40 tSN := fun h => by
  obtain ⟨z, hz, -, oz, hoz, -⟩ :=
    (h.2 κSN (mkσ_at _ _ _) discSN (RunState.Laid.of_laid wfSN.laid) toksSN restartSN
      (GState.callIdle_nil rfl)).hself _ _ rfl hbSN (by decide) (by decide) (by decide) rfl
  exact hz (single_heap hoz).1

theorem notReadyDomSN :
    ¬ SwapReadyDom A [] (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => False)
      sSN .put 0x40 tSN :=
  fun h => notReadySN (SwapReady.of_dom effSN h)

end SelfNeg

/-! ## A guarded put into a shared ref lifts (`hput`)

The multi-threaded ref `x` (`0x40`, count `-1`, null), held only by the
call and by no slot; the frame holds the protected `w` (`0x80`,
multi-threaded at `-1`). The call puts the scalar `3` into `x`. `x` is at
a nonpositive count, shared, outside `Q`, and the operation is a put, so
`hput` asks, at every state, that no get window be open on `x`
(`noWindowP`): a window's lender (`Lender.WinOK`) is a chain of owning
edges to `x` (no object has a slot to `x` in the call's view), the ref
itself when persistent (`x` is at `-1`), or a reference parked to `x`;
and a parked reference to `x` beside the call's one is excluded, since
the call's drop of `x` exhausts it (`DisciplineP.parked_not_exhausts`). -/

section PutOK

def lP : List (Nat × Obj) := [(0x40, refO (-1) 0), (0x80, cO (-1))]

def VP : AllocView := BackedFixture.backedOf lP

def rdP : ByteReader := readerOf lP

def κP : RunState := mkσ VP rdP (heldOf [(0x40, 1), (0x80, 1)])

def sP : CallState := CallState.entry [0x40] VP rdP

def rdP' : ByteReader := writeBytes rdP 0x40 (refO (-1) 3).encode

/-- After the put: `x` holding the scalar `3`. -/
def tP : CallState :=
  ⟨{ sP.view with heap := sP.view.heap.set 0x40 ((refO (-1) 0).1, .sealed .ref 16 [3]) }, rdP',
    fun q => sP.held q + (refO (-1) 0).2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    sP.raw, sP.resv⟩

/-- What the call protects: `w`. -/
abbrev QP : Nat → Prop := (· = 0x80)

/-- The caller's frame holding `w`, nothing of `x`. -/
def hfPu : Nat → Nat := fun q => if q = 0x80 then 1 else 0

/-- A suspended level with the frame `hfPu`, protecting `w`. -/
abbrev ΨP : RetPolicy := [(QP, hfPu)]

theorem heap_casesP {c : Nat} {o : Obj} (h : sP.view.heap c = some o) :
    (c = 0x40 ∧ o = refO (-1) 0) ∨ (c = 0x80 ∧ o = cO (-1)) := by
  have hm := mem_of_lookup (l := lP) h
  simp only [lP, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  exact hm

theorem hbP : tP.view.heap 0x40 = some ((refO (-1) 0).1, .sealed .ref 16 [3]) := by
  simp [tP, LeanHeap.set]

/-- **The put is a contract exchange** (`RefSwapEffect` at `.put`): the
old word null, the new the scalar `3`, on the atomic path (`x` at `-1`). -/
theorem effP : RefSwapEffect A (fun _ => False) .put sP 0x40 tP :=
  ⟨refO (-1) 0, 16, 0, 3, rdP', .root (.inl (show 0 < sP.held 0x40 by decide)), rfl, rfl,
    ⟨rfl, by decide⟩, .inl ⟨by decide, .inr (.inl (by decide))⟩,
    fun q => by rw [refs_3]; exact Nat.zero_le _, writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem runP {E : RuntimeEnv A} : IRun E (fun _ => False) sP [.refSwap .put 0x40 tP] tP :=
  .refSwap effP (.nil _)

theorem discPu : Discipline QP hfPu κP :=
  disc_gen ⟨globalCount_of_check (l := lP) (by decide), fun _ h => nomatch h⟩
    (le_held_one (by decide) (by decide) fun q e e' => by simp [hfPu, e'])
    rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact .root (show 1 ≤ hfPu 0x80 by decide))
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show κP.g.V.heap 0x80 = some (cO (-1)) from rfl) ho
      exact absurd hu (by decide))

theorem wfP : VP.WF A rdP := BackedFixture.backedOf_wf (by decide) (by decide) (by decide)

theorem laidP : κP.Laid A hfPu := RunState.Laid.of_laid wfP.laid

theorem toksP : κP.g.TokensOK := toks_backed _ _

theorem restartP : RestartOK QP hfPu (fun _ => False) κP sP where
  roots _ h := h.elim
  protect c _ hq o ho := by
    subst hq; obtain rfl := pin (show sP.view.heap 0x80 = some (cO (-1)) from rfl) ho; decide
  ranges c o ho := by
    rcases heap_casesP ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (unfold RcRange; decide)
  backed := BackedFixture.backedOf_backed _

/-- **No get window on `x`, at every state the domain asks**: a window's
lender is a chain of owning edges to `x` (none: no object of the call's
view has a slot to `x`), `x` itself when persistent (it is at `-1`), or
a reference parked to `x`, which the call's drop of its one reference
would exhaust beside it (`DisciplineP.parked_not_exhausts`). -/
theorem noWindowP {Pw : Nat → Prop} {σ : RunState} (hA : σ.At sP) (hd : DisciplineP QP Pw hfPu σ) :
    ∀ op ∈ σ.g.pend, op.getWord? 0x40 = none := by
  intro op hop
  cases op with
  | refGet x' w ph l =>
    simp only [PendingOp.getWord?]
    split
    · next e =>
      subst e
      exfalso
      obtain ⟨-, hxD, -, -, -, hl, -⟩ := hd.pendWF.lender _ hop
      have hx : σ.g.V.heap 0x40 = some (refO (-1) 0) := by rw [hA.view]; rfl
      have noEdge : ∀ y, ¬ σ.g.OwnsEdge y 0x40 := fun y ⟨o, ho, hlt⟩ => by
        rw [hA.view] at ho
        rcases heap_casesP ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rw [show (refO (-1) 0).2.refs = [] by decide] at hlt; simp at hlt
        · rw [show (cO (-1)).2.refs = [] by decide] at hlt; simp at hlt
      have noChain : ∀ chain, ¬ σ.g.ChainTo chain 0x40 := fun _ ⟨_, _, _, src, _, he⟩ => noEdge src he
      rcases hl with hl | ⟨-, o, ho, h0⟩ | ⟨chain, rfl, -⟩
      · cases l with
        | parked q =>
          have hq : q = 0x40 := hl
          subst hq
          have hpk : 1 ≤ σ.g.pendHeld 0x40 := by
            exact Nat.le_trans (by simp [PendingOp.parked, Lender.parkedAt])
              (PendingOp.parked_le_pendHeld hop 0x40)
          have ha : 1 ≤ σ.mine 0x40 := by rw [hA.mine]; decide
          exact hd.parked_not_exhausts ha hpk hxD
            (.mk (n := 1) [] hx (by decide) List.nodup_nil (fun _ h => nomatch h) (by simp [edgesFrom]))
        | slot chain => exact noChain chain hl
        | persistent chain => exact noChain chain hl.1
        | call chain => exact hl.elim
      · rw [hx] at ho; cases ho; exact absurd h0 (by decide)
      · have := hd.noCallLoan _ hop
        simp [PendingOp.callLent] at this
    · rfl
  | _ => rfl

/-- **What the guarded put leaves the call**, at every state the domain
asks: `hput` by an actual argument (`noWindowP`), its guards holding (`x`
at `-1`, shared, outside `Q`, a put); `hself` and `hupd` off the count,
`hkeep` off the operation. -/
theorem swapReadyP : SwapReady A ΨP QP QP (fun _ => False) hfPu (fun _ => False) sP .put 0x40 tP := by
  refine ⟨fun _ h => absurd h (by decide), fun σ hA hd _ _ _ _ => ?_⟩
  have hx : σ.g.V.heap 0x40 = some (refO (-1) 0) := by rw [hA.view]; rfl
  refine ⟨fun o _ ho _ h => ?_, fun _ _ _ _ _ _ => noWindowP hA hd, fun _ _ _ _ _ hk => absurd rfl hk,
    fun o _ ho _ h => ?_⟩
  · rw [hx] at ho; cases ho; exact absurd h (by decide)
  · rw [hx] at ho; cases ho; exact absurd h (by decide)

/-- **`hput`'s guards hold at the put**, so the residual is asked with
content: `x` at a nonpositive count, shared by count, outside `Q`. -/
theorem putGuards :
    (refO (-1) 0).1.rc ≤ 0 ∧ isUnshared (refO (-1) 0).1.rc = false ∧ ¬ QP 0x40 := by
  decide

/-- The lift's end: `x` holding the scalar, the run idle. -/
abbrev FinP : RunState → CallState → Prop := fun τ _ =>
  τ.g.V.heap 0x40 = some ((refO (-1) 0).1, .sealed .ref 16 [3]) ∧ τ.g.CallIdle

theorem finP {σ : RunState} (hσ : σ.g.CallIdle) : ∀ τ : RunState, Discipline QP hfPu τ →
    τ.Laid A hfPu → τ.g.TokensOK → τ.At tP → RestartOK QP hfPu (fun _ => False) τ tP →
    (σ.g.CallIdle → τ.g.CallIdle) → FinP τ tP :=
  fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view]; exact hbP, hi hσ⟩

/-- **The guarded put lifts** through the fast-path builder. -/
theorem liftsFastP {E : RuntimeEnv A} :
    ILiftsR A ΨP QP QP (fun _ => False) hfPu (OtherStepB A ΨP QP hfPu) (fun _ => False) FinP κP sP
      [.refSwap .put 0x40 tP] :=
  IRun.iLiftsRLe_fast hRB (fun _ h => h) (by decide) (runP (E := E)) trivial ⟨swapReadyP, trivial⟩
    (finP (GState.callIdle_nil rfl)) (mkσ_at _ _ _) discPu laidP toksP restartP
    (fun _ => GState.callIdle_nil rfl)

/-- **The guarded put lifts** through the slow-path builder too. -/
theorem liftsMarksP {E : RuntimeEnv A} :
    ILiftsR A ΨP QP QP (fun _ => False) hfPu (OtherStepB A ΨP QP hfPu) (fun _ => False) FinP κP sP
      [.refSwap .put 0x40 tP] :=
  IRun.iLiftsRLe_marks hRB (fun _ h => h) (by decide) (runP (E := E)) trivial ⟨swapReadyP, trivial⟩
    (finP (GState.callIdle_nil rfl)) (mkσ_at _ _ _) discPu laidP toksP restartP
    (fun _ => GState.callIdle_nil rfl)

/-- **The guarded put runs to its end** (`ILiftsR.run`). -/
theorem runFastP {E : RuntimeEnv A} :
    ∃ c p τ, GRun (OwnStepM A ΨP QP QP hfPu) (OtherStepB A ΨP QP hfPu) c p κP τ ∧ τ.At tP ∧ FinP τ tP :=
  ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => h) (fun _ h h' => absurd h h')
    (runP (E := E)) (liftsFastP (E := E)) (fun _ _ _ => trivial) (mkσ_at _ _ _) discPu laidP toksP

end PutOK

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
