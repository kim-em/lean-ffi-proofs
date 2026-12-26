/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.LentMark
import LeanObjectModelTests.RelyBacked
import LeanObjectModelTests.IRunBuild
import LeanObjectModelTests.BackedFixture

/-!
# The restarts built with a slow-path mark (IRUN-BUILD-2b)

`tests/LeanObjectModelTests/LentMark.lean`'s world: the call holds one
reference to the single-threaded `xX` (`0x40`, count 2, of `xQ`), its
caller's frame the other (`xhf`), and marks it (`lean_mark_mt(xX)`). The
mark takes the slow path: its walk writes `xX` to `-2`.

* `segmentB`: the call's own marking of `xX` alone is a mark segment at
  the backed rely step `OtherStepB` (`MarkSegmentR`), built as
  `MarkSegment.solo` builds one at `OtherStep`.
* `liftsX`: at the own steps' `xQ₀ = ∅`, the mark is ready
  (`CallState.MarkReady`: in the mark domain, the caller's frame holding
  `xX`), the run `[mark xX]` lifts through `IRun.iLiftsRLe_marks_ofDom`,
  and `ILiftsR.run` runs the lift through `segmentB` to a state at the
  event's end, `xX` at `-2`, idle.
* `not_ready_xQ`, `not_restarts_xQ`: at `Q₀ = xQ` the mark is not ready
  and no restart of it exists (`IRestartsRLe`'s mark clause asks
  `MarkDom` first, `LentMark.not_markDom`).
* `hM_needed`: the frame's hold on `xX` (`MarkReady`'s second conjunct,
  `MarkSegmentR.runOK`'s `hM`) is needed. With the call holding both
  references and the frame none (`hf0`), every other premise of
  `MarkSegmentR.runOK` holds, the segment exists, and its end is outside
  the discipline: `xX` at `-2` is a protected multi-threaded object no
  stable reach from the frame retains (`DisciplineP.retained`).

* `segmentS`, `runOK_stutter`, `liftsS`: another thread's step inside
  the slow walk. A stutter (`RelyBacked.Busy.stutter_of`) at the busy
  state after the call's start is a backed rely step, `RunOK.other`
  keeps what a restart carries across it, and the segment with it inside
  keeps the discipline and `RunOK` (`MarkSegmentR.runOK`) and is one the
  mark lifts and runs through. `segmentS` and `liftsS` state the
  segment's parts (`StutterParts`: the start, the rely step at the busy
  state, the walk's busy run, the finish), so the solo segment does not
  satisfy them; `segment_of_parts` forms the segment from them, and
  `liftsS` states the mark's execution as those parts. This rely step is a stutter, changing
  nothing, at `Q₀ = ∅`. `MarkSpill`'s busy segment
  (`RelyBacked.Busy.segmentPB`) cannot serve: its view has no allocator
  record, so `HeapBacked`, which `RunOK` carries, fails there.
* `segmentK`, `runOK_stepK`, `liftsK`: a rely step changing the state
  inside the slow walk, at `Q₀ = {w}` for a shared box `w` the call holds,
  every object allocator-backed (`BackedFixture.backedOf`). Another
  thread's `lean_inc_ref(w)` at the busy state after the call's start
  (`stepK`, `w` from `-3` to `-4`) is a backed rely step; `RunOK.other`
  keeps what a restart carries across it with `protect` read at `w`
  (`protect_live`); the segment with it inside keeps the discipline and
  `RunOK`, and the mark lifts and runs through it.
-/

namespace LeanObjectModelTests.IRunBuildSlow

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnApply LeanObjectModelTests.LentMark
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.ArrayGlobal (countApart_ofList countWordAt_ofList)

private abbrev A : AddrProfile := .aarch64_va48

/-- The backed rely step gives what the slow restarts ask of it. -/
theorem hRBx {Q : Nat → Prop} {hf : Nat → Nat} : ∀ c p σ σ', OtherStepB A [] Q hf c p σ σ' →
    OtherStep A [] Q hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ') :=
  fun _ _ _ _ h => ⟨OtherStepPB.toOtherStepP h, OtherStepPB.heapBacked h⟩

/-- **The call's own marking of `0x40` alone, a mark segment at the
backed rely step**: `MarkSegment.solo`'s construction, the walk's run
having no other threads' step (`GRun.markSoloRun`), so at any rely. -/
theorem soloB {hf : Nat → Nat} {u₀ : RunState} {o : Obj} {M : List Nat} {t : MarkWalk}
    (hd : Discipline xQ hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (ho : u₀.g.V.heap 0x40 = some o) (hu : isUnshared o.1.rc = true) (hm : 0 < u₀.mine 0x40 + hf 0x40)
    (hpre : MarkMtPre 0x40 u₀.g.V) (hMs : MarkSet isUnshared u₀.g.V.heap 0x40 M)
    (hQ : ∀ x ∈ M, ¬ xQ₀ x) (hR : ∀ x ∈ M, ¬ u₀.g.Reserved x)
    (hOA : ∀ x ∈ M, ¬ OtherAccessible hf u₀ x) (hDA : ∀ x ∈ M, ¬ DelAccess u₀ x)
    (hPR : ∀ x ∈ M, ¬ u₀.g.PendReach x)
    (ht : MarkRun isUnshared markMtRc (.start u₀.g.V.heap 0x40) t) (hte : t.todo = []) :
    ∃ (V : AllocView) (rd : ByteReader) (K : List InFlight),
      MarkSegmentR A [] xQ₀ xQ hf (OtherStepB A [] xQ hf) 0x40 t.reqs u₀
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } } ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd := by
  obtain ⟨c₄, p₄, s₁, V, rd, K, hrun, hfin, hrq, hW, -⟩ :=
    GRun.markSoloRun (A := A) (Ψ := []) hd hl hidle ho hm hMs hQ ht hte
  have hst := OwnStepM.markStart_of_private (A := A) (Ψ := []) (Q₀ := xQ₀) hd hl hidle ho hu hm hMs hpre
    fun x hx => ⟨hQ x hx, hOA x hx, hDA x hx, hR x hx, hPR x hx⟩
  refine ⟨V, rd, K, ⟨hidle, hidle, .inr ⟨_, _, _, _, _, _, u₀.markStart hf 0x40 M, s₁, hst,
    fun hi => ?_, ⟨u₀.markRecord hf 0x40 M, by simp [RunState.markStart], rfl, rfl⟩,
    hrun.mono (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.elim), hfin, hrq⟩⟩, hW⟩
  have := hi (u₀.markRecord hf 0x40 M) (by simp [RunState.markStart])
  simp [RunState.markRecord] at this

/-- **`xX`'s marking is a segment at the backed rely step**, its end with
`xX` at `markMtRc 2 = -2`. -/
theorem segmentB : ∃ reqs τ, MarkSegmentR A [] xQ₀ xQ xhf (OtherStepB A [] xQ xhf) 0x40 reqs xs τ ∧
    τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) := by
  obtain ⟨t, ht, hte⟩ := xrun
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, hW⟩ := soloB xdisc xlaid xidle xs_at xu xhm preX markSetX (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact xowned.1 h.accessible)
    (fun x hx h => by rw [hp x hx] at h; exact xowned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  refine ⟨_, _, hS, ?_⟩
  show V.heap 0x40 = _
  rw [hW.1]; decide

/-- What a restart carries, at any call state over `xV`: no global, no
object of `xQ₀ = ∅`, `xX`'s count in range and its block allocated. -/
theorem restartOKx {hf : Nat → Nat} {σ : RunState} {s : CallState} (hv : s.view = xV) :
    RestartOK xQ₀ hf (fun _ => False) σ s where
  roots _ h := h.elim
  protect _ _ hq := (hq : False).elim
  ranges c o ho := by
    rw [hv] at ho
    have h1 := mem_of_lookup (l := xl) ho
    simp only [xl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    exact ⟨by decide, by decide⟩
  backed := by
    unfold AllocView.Backed
    rw [hv]
    intro c o ho _
    have h1 := mem_of_lookup (l := xl) ho
    simp only [xl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨8, by decide⟩

/-- The lift's end: `xX` at `-2`, the run idle. -/
abbrev FinX : RunState → CallState → Prop := fun τ _ =>
  τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) ∧ τ.g.CallIdle

/-- **A slow mark of `xX` from `xs` lifts at the backed rely step, and
runs through its segment** (`IRun.iLiftsRLe_marks_ofDom`, `ILiftsR.run`),
for any segment ending with `xX` at `-2`: at `xQ₀ = ∅` the mark is ready
(`MarkDom`, the frame holding `xX`), the restart is the one over `xV`
(`restartOKx`), and `Fin` holds at every end state carrying the
invariants at the mark's call state (its view `xX` at `-2`, idle as the
entry is). Through the segment the lift runs to a state at the event's
end. -/
theorem lift_of_segment (E : RuntimeEnv A) {reqs : List Nat} {τ : RunState}
    (hS : MarkSegmentR A [] xQ₀ xQ xhf (OtherStepB A [] xQ xhf) 0x40 reqs xs τ)
    (hτ : τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2)) : ∃ c p τ',
    GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStepB A [] xQ xhf) c p xs τ' ∧
      τ'.At (xcs.withView τ.g.V τ.g.rd) ∧ FinX τ' (xcs.withView τ.g.V τ.g.rd) ∧
      ILiftsR A [] xQ₀ xQ (fun _ => False) xhf (OtherStepB A [] xQ xhf) (fun _ => False) FinX xs xcs
        [.mark 0x40 reqs τ.g.V τ.g.rd] := by
  have hI : IRun E (fun _ => False) xcs [.mark 0x40 reqs τ.g.V τ.g.rd] (xcs.withView τ.g.V τ.g.rd) :=
    MarkSegmentP.iRun_of_laid (hS.toP fun _ _ _ _ h => OtherStepPB.toOtherStepP h)
      (fun _ h => h.elim) xM xdisc xlaid xs_at_cs (.inr (show 0 < xmine 0x40 by decide)) (.nil _)
  have hready : CallEvent.MarksAll (CallState.MarkReady xQ₀ xQ xhf) xcs
      [.mark 0x40 reqs τ.g.V τ.g.rd] :=
    ⟨.inr ⟨.inr fun _ _ _ _ h => h, xM⟩, trivial⟩
  have hL : ILiftsR A [] xQ₀ xQ (fun _ => False) xhf (OtherStepB A [] xQ xhf) (fun _ => False) FinX
      xs xcs [.mark 0x40 reqs τ.g.V τ.g.rd] :=
    IRun.iLiftsRLe_marks_ofDom hRBx (fun _ h => h.elim) (by decide) hI hready trivial
      (fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view]; exact hτ, hi xidle⟩)
      xs_at_cs xdisc xlaid xtoks (restartOKx rfl) (fun _ => xidle)
  have hE : IEnvStepsR A [] xQ₀ xQ (fun _ => False) xhf (OtherStepB A [] xQ xhf) xs xcs
      [.mark 0x40 reqs τ.g.V τ.g.rd] :=
    ⟨τ, hS, rfl, rfl, fun _ _ _ => trivial⟩
  obtain ⟨c, p, τ', hrun, hA, hfin⟩ :=
    ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => h.elim) xM hI hL hE
      xs_at_cs xdisc xlaid xtoks
  exact ⟨c, p, τ', hrun, hA, hfin, hL⟩

/-- **The slow mark of `xX` lifts, and runs through `segmentB`.** -/
theorem liftsX (E : RuntimeEnv A) : ∃ reqs V rd, ∃ c p τ,
    GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStepB A [] xQ xhf) c p xs τ ∧
      τ.At (xcs.withView V rd) ∧ FinX τ (xcs.withView V rd) ∧
      ILiftsR A [] xQ₀ xQ (fun _ => False) xhf (OtherStepB A [] xQ xhf) (fun _ => False) FinX xs xcs
        [.mark 0x40 reqs V rd] := by
  obtain ⟨reqs, τ, hS, hτ⟩ := segmentB
  obtain ⟨c, p, τ', h⟩ := lift_of_segment E hS hτ
  exact ⟨reqs, τ.g.V, τ.g.rd, c, p, τ', h⟩

/-! ### Another thread's step inside the slow walk

`sM`, the state after the call's start of `xX`'s marking: busy, the
call's record reserving `xX`. Another thread's stutter there
(`RelyBacked.Busy.stutter_of`) is a backed rely step (`stutterM`), at
which `RunOK.other` keeps what a restart carries (`runOK_stutter`). The
segment with the stutter between the start and the walk's iterations
(`segmentS`, stated by its parts, `StutterParts`) keeps the discipline
and `RunOK` (`MarkSegmentR.runOK`), and the mark lifts and runs through
it (`liftsS`). -/

/-- The state after the call's start of `xX`'s marking. -/
abbrev sM : RunState := xs.markStart xhf 0x40 [0x40]

/-- The call's start of the marking, at `xQ₀ = ∅`, is an own step. -/
theorem hstM : ∃ c p, OwnStepM A [] xQ₀ xQ xhf c p xs sM := by
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  exact ⟨_, _, OwnStepM.markStart_of_private (A := A) (Ψ := []) (Q₀ := xQ₀) xdisc xlaid xidle xs_at xu
    xhm markSetX preX fun x hx => by
      rw [hp x hx]
      exact ⟨fun h => h, fun h => xowned.1 h.accessible, xowned.2,
        GState.not_reserved_nil rfl _, GState.not_pendReach_nil rfl _⟩⟩

theorem busyM : ¬ sM.g.CallIdle := fun hi => by
  have := hi (xs.markRecord xhf 0x40 [0x40]) (by simp [RunState.markStart])
  simp [RunState.markRecord] at this

theorem discM : Discipline xQ xhf sM := by
  obtain ⟨_, _, h⟩ := hstM
  exact (h.discipline_mut (fun _ h => h.elim) xM xdisc).2.1

/-- **Another thread's stutter at the busy `sM` is a backed rely step.** -/
theorem stutterM : OtherStepB A [] xQ xhf (fun _ => 0) (fun _ => 0) sM sM :=
  ⟨RelyBacked.Busy.stutter_of sM rfl discM.committed, GState.BackingKept.refl _⟩

/-- What a restart carries, at `sM`: from `xs`'s by the start, a busy
walk step (`GRun.runOK` on the one step). -/
theorem runOKM : RunOK xQ₀ xhf (fun _ => False) sM := by
  obtain ⟨_, _, h⟩ := hstM
  exact (GRun.runOK (R := OtherStepB A [] xQ xhf) hRBx (fun _ h => h.elim) xM
    (.own ⟨h, .inr busyM⟩ (.done _)) xdisc (RunOK.of_restartOK (restartOKx rfl) xs_at_cs)).2

/-- **`RunOK.other` at a real rely step inside the walk**: the stutter at
the busy `sM`, its backing kept. -/
theorem runOK_stutter : RunOK xQ₀ xhf (fun _ => False) sM :=
  runOKM.other (OtherStepPB.otherStepP stutterM) discM (fun _ h => h.elim)
    (OtherStepPB.heapBacked stutterM runOKM.backed)

/-- **The parts of a segment with another thread's step inside the
walk**: the call's start from `xs` to the busy `sM`, another thread's
step at `sM` (the stutter `stutterM`), the walk's busy run from the state
that step leaves, and the call's finish; and the segment these parts
form (`segment_of_parts`). Stating the rely step at the busy `sM` is what
makes this fixture's segment one with another thread's step inside the
walk: the solo segment (`segmentB`) has no such part. -/
def StutterParts (reqs : List Nat) (τ : RunState) : Prop :=
  ∃ (c₀ p₀ c p c₁ p₁ : Nat → Nat) (s₁ : RunState),
    OwnStepM A [] xQ₀ xQ xhf c₀ p₀ xs sM ∧ ¬ sM.g.CallIdle ∧
    OtherStepB A [] xQ xhf (fun _ => 0) (fun _ => 0) sM sM ∧
    GRun (fun c p a b => OwnStepM A [] xQ₀ xQ xhf c p a b ∧ ¬ b.g.CallIdle)
      (OtherStepB A [] xQ xhf) c p sM s₁ ∧
    OwnStepM A [] xQ₀ xQ xhf c₁ p₁ s₁ τ ∧ τ.g.CallIdle ∧
    ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs

/-- **The parts form a segment**, its busy run the rely step at `sM`
followed by the walk's busy run (`GRun.env`). -/
theorem segment_of_parts {reqs : List Nat} {τ : RunState} (h : StutterParts reqs τ) :
    MarkSegmentR A [] xQ₀ xQ xhf (OtherStepB A [] xQ xhf) 0x40 reqs xs τ := by
  obtain ⟨_, _, _, _, _, _, s₁, hst, hb, hR, hrun, hfin, hτi, hrq⟩ := h
  exact ⟨xidle, hτi, .inr ⟨_, _, _, _, _, _, sM, s₁, hst, hb,
    ⟨xs.markRecord xhf 0x40 [0x40], by simp [RunState.markStart], rfl, rfl⟩,
    .env hR hrun, hfin, hrq⟩⟩

/-- **`xX`'s marking with another thread's step inside it**: the call's
start, the stutter at `sM`, the walk's iterations and finish
(`GRun.markSoloRun`), as parts (`StutterParts`) of a segment at the
backed rely step, its end at the mark event's end call state with `xX` at
`-2`, idle. -/
theorem segmentS : ∃ reqs τ, StutterParts reqs τ ∧ τ.At (xcs.withView τ.g.V τ.g.rd) ∧
    τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) := by
  obtain ⟨t, ht, hte⟩ := xrun
  obtain ⟨c₄, p₄, s₁, V, rd, K, hrun, hfin, hrq, hW, -⟩ :=
    GRun.markSoloRun (A := A) (Ψ := []) (Q₀ := xQ₀) xdisc xlaid xidle xs_at xhm markSetX
      (fun _ _ h => h) ht hte
  obtain ⟨c, p, hst⟩ := hstM
  refine ⟨_, { xs with g := { xs.g with V := V, rd := rd, L := xs.g.L ++ K } },
    ⟨_, _, _, _, _, _, s₁, hst, busyM, stutterM,
      hrun.mono (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.elim), hfin, xidle, hrq⟩,
    ⟨rfl, rfl, xs_at_cs.mine, xs_at_cs.mineTok, xs_at_cs.raw, xs_at_cs.resv, xs_at_cs.nodup⟩, ?_⟩
  show V.heap 0x40 = _
  rw [hW.1]; decide

/-- **The segment with the stutter keeps the discipline and what a
restart carries** (`MarkSegmentR.runOK`, its rely case taken). -/
example : ∃ reqs τ, StutterParts reqs τ ∧ Discipline xQ xhf τ ∧ RunOK xQ₀ xhf (fun _ => False) τ := by
  obtain ⟨reqs, τ, hP, -, -⟩ := segmentS
  exact ⟨reqs, τ, hP, (segment_of_parts hP).runOK hRBx (fun _ h => h.elim) xM xdisc
    (RunOK.of_restartOK (restartOKx rfl) xs_at_cs)⟩

/-- **The slow mark of `xX` lifts, and its execution is the segment with
the stutter**: the lift, and the execution of the event stated by its
parts (`StutterParts`: the call's start, another thread's step at the
busy `sM`, the walk's busy run, the finish) to a state at the event's end
call state, `xX` at `-2`, idle (`FinX`). A run without the step at `sM`
does not give these parts. `ILiftsR` itself quantifies over every segment
of the mark, so the lift's statement is `liftsX`'s. -/
theorem liftsS (E : RuntimeEnv A) : ∃ reqs τ, StutterParts reqs τ ∧
    τ.At (xcs.withView τ.g.V τ.g.rd) ∧ FinX τ (xcs.withView τ.g.V τ.g.rd) ∧
      ILiftsR A [] xQ₀ xQ (fun _ => False) xhf (OtherStepB A [] xQ xhf) (fun _ => False) FinX xs xcs
        [.mark 0x40 reqs τ.g.V τ.g.rd] := by
  obtain ⟨reqs, τ, hP, hA, hτ⟩ := segmentS
  have hτi : τ.g.CallIdle := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hτi, -⟩ := hP
    exact hτi
  obtain ⟨-, -, -, -, -, -, hL⟩ := lift_of_segment E (segment_of_parts hP) hτ
  exact ⟨reqs, τ, hP, hA, ⟨hτ, hτi⟩, hL⟩

/-- **At `Q₀ = xQ` the mark of `xX` is not ready**: not on the fast path
(`xX` unshared), not in the mark domain (`LentMark.not_markDom`). -/
theorem not_ready_xQ : ¬ CallState.MarkReady xQ xQ xhf xcs 0x40 := by
  rintro (h | ⟨h, -⟩)
  · rcases h with h | ⟨o, ho, hu⟩
    · exact absurd h (by decide)
    · change xs.g.V.heap 0x40 = some o at ho
      rw [xs_at] at ho; cases ho; exact absurd hu (by decide)
  · exact not_markDom h

/-- **At `Q₀ = xQ` no restart of the mark of `xX` exists**, at any rely
step, globals and end: `IRestartsRLe`'s mark clause asks `MarkDom` of
the run state's heap first. -/
theorem not_restarts_xQ {R : RelyStep} {G : Nat → Prop} {Fin : RunState → CallState → Prop}
    {reqs : List Nat} {V : AllocView} {rd : ByteReader} {evs : List CallEvent} :
    ¬ IRestartsRLe A [] xQ xQ (fun _ => False) xhf R G Fin xs xcs (.mark 0x40 reqs V rd :: evs) := by
  intro h
  unfold IRestartsRLe at h
  exact not_markDom h.1

/-! ### The frame's hold is needed

`hs`, `xs` with the call holding both of `xX`'s references (`mine =
held`) and the caller's frame none (`hf0`). The discipline holds at `hs`,
as does what a restart carries, and `xX`'s marking is in the mark domain
at `xQ₀ = ∅` and is a segment at the backed rely step; only `hM` fails,
and the segment's end is outside the discipline. -/

def hf0 : Nat → Nat := fun _ => 0

def hs : RunState := ⟨⟨xV, xrd, xheld, [], [], [], [], [], [], []⟩, xheld, fun _ => False, fun _ => False, none⟩

def hcs : CallState := ⟨xV, xrd, xheld, [], []⟩

theorem hs_at : hs.g.V.heap 0x40 = some xX := rfl

theorem hs_at_cs : hs.At hcs :=
  ⟨rfl, rfl, rfl, fun _ => by simp [hs, hcs], fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

theorem hdisc : Discipline xQ hf0 hs where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv xV xheld [] [] from
    ⟨globalCount_of_check (l := xl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => Nat.le_of_eq (Nat.add_zero _)
  committed := RunState.committed_of_nil rfl fun q => Nat.le_of_eq (Nat.add_zero _)
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList xl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [hs_at] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨not_reach_xX ?_, not_reach_xX ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [hs_at] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [hs])
  pendingEdge := .of_nil (by simp [hs]) fun _ _ => by simp [hs]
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

theorem howned : ¬ Accessible hf0 hs 0x40 ∧ ¬ DelAccess hs 0x40 :=
  hdisc.owned 0x40 xX rfl hs_at xu

/-- No object of the marked heap has a reference to `xX`. -/
theorem marked_refs {y : Nat} {o : Obj}
    (h : (hs.g.V.heap.markRc [0x40] markMtRc).stable y = some o) : o.2.refs.count 0x40 = 0 := by
  obtain ⟨o₁, h1, rfl⟩ := LeanHeap.stable_some h
  refine Nat.eq_zero_of_le_zero (Nat.le_trans (ObjBody.stable_count_le _ _) ?_)
  simp only [LeanHeap.markRc] at h1
  split at h1
  · cases e : hs.g.V.heap y with
    | none => rw [e] at h1; cases h1
    | some o₂ =>
      rw [e] at h1; cases h1
      have h2 := mem_of_lookup (l := xl) e
      simp only [xl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      decide
  · have h2 := mem_of_lookup (l := xl) h1
    simp only [xl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    decide

/-- **Without the frame's hold, a slow mark's segment leaves the
discipline**: every premise of `MarkSegmentR.runOK` but `hM` holds at
`hs` (`MarkDom` at `xQ₀`, the discipline, what a restart carries), the
segment exists at the backed rely step (`soloB`), and at its end `xX`,
of `xQ`, is at `-2` with no stable reach from a reference of the frame
(`hf0`), against `DisciplineP.retained`. -/
theorem hM_needed : (¬ ∀ a, xQ a → ¬ xQ₀ a → 0 < hf0 a) ∧ MarkDom xQ₀ hs.g.V.heap 0x40 ∧
    Discipline xQ hf0 hs ∧ RunOK xQ₀ hf0 (fun _ => False) hs ∧
    ∃ reqs τ, MarkSegmentR A [] xQ₀ xQ hf0 (OtherStepB A [] xQ hf0) 0x40 reqs hs τ ∧
      ¬ Discipline xQ hf0 τ := by
  refine ⟨fun h => absurd (h 0x40 rfl id) (by decide), .inr fun _ _ _ _ h => h, hdisc,
    RunOK.of_restartOK (restartOKx (s := hcs) rfl) hs_at_cs, ?_⟩
  obtain ⟨t, ht, hte⟩ := xrun
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, hW⟩ := soloB (u₀ := hs) (M := [0x40]) hdisc xwf.laid.laidOff
    (GState.callIdle_nil rfl) hs_at xu (by decide) preX markSetX (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact howned.1 h.accessible)
    (fun x hx h => by rw [hp x hx] at h; exact howned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  refine ⟨_, _, hS, fun hd' => ?_⟩
  obtain ⟨hV, -, -⟩ := hW
  subst hV
  have hx : (hs.g.V.heap.markRc [0x40] markMtRc) 0x40 = some ({ xX.1 with rc := -2 }, xX.2) := by
    decide
  have hr := (hd'.retained 0x40 _ rfl hx (by decide)).phys_of_nil rfl
  cases hr with
  | root h => exact absurd h (by decide)
  | edge _ hy hlt _ =>
    rw [marked_refs hy] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-! ### A rely step changing the state inside the slow walk, at a non-empty `Q₀`

`ku3`: `xX` (`0x40`, count 2, lent: the call one reference, the frame the
other) and the shared box `w` (`0x100`, count `-3`, of `Q₀ = {w}`: the
call, the frame and another thread one reference each), every object
allocator-backed (`BackedFixture.backedOf`). The call marks `xX`, its
segment at the backed rely step (`segmentK`): its start, then another
thread's `lean_inc_ref(w)` at the busy state (`stepK`, a primitive
`incRefN`, `w` to `-4`, its block kept), then the walk's iterations and
finish from that state (`GRun.markSoloRun` from `ku4`, the idle state
with `w` at `-4`, whose start state the increment reaches). Across the
increment `RunOK.other` keeps what a restart carries (`runOK_stepK`),
`protect` with content: the call reaches `w` by its own reference, `w`
of `Q₀` (`protect_live`), at `-3` before and `-4` after. The mark lifts
and runs through the segment (`liftsK`), ending at `xX` at `-2` and `w`
at `-4`. -/

/-- The objects: `xX`, and `w` at count `n`. -/
def kl (n : Int) : List (Nat × Obj) := [(0x40, xX), (0x100, box n)]

abbrev kV (n : Int) : AllocView := BackedFixture.backedOf (kl n)

abbrev krd (n : Int) : ByteReader := readerOf (kl n)

/-- The references: `xX`'s two, `w`'s `h`. -/
abbrev kheld (h : Nat) : Nat → Nat := heldOf [(0x40, 2), (0x100, h)]

/-- The call's references, and its caller's frame's: one each of `xX` and `w`. -/
def kmine : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

def khf : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

abbrev kQ : Nat → Prop := fun q => q = 0x40 ∨ q = 0x100

abbrev kQ₀ : Nat → Prop := (· = 0x100)

def kg (n : Int) (h : Nat) : GState := ⟨kV n, krd n, kheld h, [], [], [], [], [], [], []⟩

def ku (n : Int) (h : Nat) : RunState := ⟨kg n h, kmine, fun _ => False, fun _ => False, none⟩

abbrev ku3 : RunState := ku (-3) 3

abbrev ku4 : RunState := ku (-4) 4

/-- The busy states after the call's start of `xX`'s marking. -/
abbrev sM3 : RunState := ku3.markStart khf 0x40 [0x40]

abbrev sM4 : RunState := ku4.markStart khf 0x40 [0x40]

def kcs3 : CallState := ⟨kV (-3), krd (-3), kmine, [], []⟩

theorem kat3X : ku3.g.V.heap 0x40 = some xX := rfl
theorem kat4X : ku4.g.V.heap 0x40 = some xX := rfl
theorem kat3W : ku3.g.V.heap 0x100 = some (box (-3)) := rfl
theorem kat4W : ku4.g.V.heap 0x100 = some (box (-4)) := rfl

theorem kcases {n : Int} {x : Nat} {o : Obj} (h : (kV n).heap x = some o) :
    (x = 0x40 ∧ o = xX) ∨ (x = 0x100 ∧ o = box n) :=
  IRunBuild.heap_cases h

theorem kno_refs {n : Int} {x : Nat} {o : Obj} (h : (kV n).heap x = some o) : o.2.refs = [] := by
  rcases kcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem not_reach_k {n : Int} {L : List InFlight} {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach (kV n).heap L (fun _ => True) roots 0x40 := by
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ => rw [kno_refs hy] at hlt; simp at hlt

/-- What the marking of `0x40` reaches is `xX` alone: no object has a field. -/
theorem kreach {n : Int} {P : Int → Bool} {x : Nat} (h : MarkReach P (kV n).heap 0x40 x) : x = 0x40 := by
  cases h with
  | root _ _ => rfl
  | child _ ha hb _ _ => rw [kno_refs ha] at hb; cases hb

theorem ksum {h : Nat} (hh : 2 ≤ h) (q : Nat) : kmine q + khf q ≤ kheld h q := by
  by_cases e1 : q = 0x40
  · subst e1; simp [kmine, khf, heldOf, List.lookup]
  · by_cases e2 : q = 0x100
    · subst e2; simpa [kmine, khf, heldOf, List.lookup] using hh
    · simp [kmine, khf, heldOf, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2]

theorem kwf3 : (kV (-3)).WF A (krd (-3)) := BackedFixture.backedOf_wf (by decide) (by decide) (by decide)
theorem kwf4 : (kV (-4)).WF A (krd (-4)) := BackedFixture.backedOf_wf (by decide) (by decide) (by decide)

theorem klaid3 : ku3.Laid A khf := RunState.Laid.of_laid kwf3.laid
theorem klaid4 : ku4.Laid A khf := RunState.Laid.of_laid kwf4.laid

theorem kinv3 : GlobalInv (kV (-3)) (kheld 3) [] [] :=
  ⟨globalCount_of_check (l := kl (-3)) (hl := [(0x40, 2), (0x100, 3)]) (by decide), fun _ h => by cases h⟩

theorem kinv4 : GlobalInv (kV (-4)) (kheld 4) [] [] :=
  ⟨globalCount_of_check (l := kl (-4)) (hl := [(0x40, 2), (0x100, 4)]) (by decide), fun _ h => by cases h⟩

theorem kdisc3 : Discipline kQ khf ku3 where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := kinv3
  markHeld_le := RunState.markHeld_le_of_nil rfl (ksum (by decide))
  committed := RunState.committed_of_nil rfl (ksum (by decide))
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (kl (-3))
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl
    · rw [kat3X] at hx; cases hx; exact absurd hrc (by decide)
    · exact .root (by decide)
  owned a o ha ho h := by
    rcases ha with rfl | rfl
    · refine ⟨not_reach_k ?_, not_reach_k ?_⟩
      · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
        · exact absurd h (by decide)
        · rw [kat3X] at ho'; cases ho'; exact absurd h0 (by decide)
      · intro h; cases h
    · rw [kat3W] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [ku, kg])
  pendingEdge := .of_nil (by simp [ku, kg]) fun _ _ => by simp [ku, kg]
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

theorem kdisc4 : Discipline kQ khf ku4 where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := kinv4
  markHeld_le := RunState.markHeld_le_of_nil rfl (ksum (by decide))
  committed := RunState.committed_of_nil rfl (ksum (by decide))
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (kl (-4))
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl
    · rw [kat4X] at hx; cases hx; exact absurd hrc (by decide)
    · exact .root (by decide)
  owned a o ha ho h := by
    rcases ha with rfl | rfl
    · refine ⟨not_reach_k ?_, not_reach_k ?_⟩
      · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
        · exact absurd h (by decide)
        · rw [kat4X] at ho'; cases ho'; exact absurd h0 (by decide)
      · intro h; cases h
    · rw [kat4W] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [ku, kg])
  pendingEdge := .of_nil (by simp [ku, kg]) fun _ _ => by simp [ku, kg]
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

theorem kM : ∀ a, kQ a → ¬ kQ₀ a → 0 < khf a := fun a ha hn => by
  rcases ha with rfl | rfl
  · decide
  · exact absurd rfl hn

theorem kowned3 : ¬ Accessible khf ku3 0x40 ∧ ¬ DelAccess ku3 0x40 := kdisc3.owned 0x40 xX (.inl rfl) rfl xu
theorem kowned4 : ¬ Accessible khf ku4 0x40 ∧ ¬ DelAccess ku4 0x40 := kdisc4.owned 0x40 xX (.inl rfl) rfl xu

theorem kpre {n : Int} : MarkMtPre 0x40 (kV n) := by
  refine ⟨.inr rfl, fun M _ c _ o ho sz fs => ?_⟩
  rcases kcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [xX, RelySteps.box]

theorem kMarkSet3 : MarkSet isUnshared ku3.g.V.heap 0x40 [0x40] := by
  have h := markSet_of_check (P := isUnshared) (H := ku3.g.V.heap) (r := 0x40) (fuel := 1) (by decide)
  have e : markClosure isUnshared ku3.g.V.heap 1 (markStart isUnshared ku3.g.V.heap 0x40) = [0x40] := by
    decide
  rw [e] at h; exact h

theorem kMarkSet4 : MarkSet isUnshared ku4.g.V.heap 0x40 [0x40] := by
  have h := markSet_of_check (P := isUnshared) (H := ku4.g.V.heap) (r := 0x40) (fuel := 1) (by decide)
  have e : markClosure isUnshared ku4.g.V.heap 1 (markStart isUnshared ku4.g.V.heap 0x40) = [0x40] := by
    decide
  rw [e] at h; exact h

theorem krun4 : ∃ t, MarkRun isUnshared markMtRc (.start ku4.g.V.heap 0x40) t ∧ t.todo = [] := by
  obtain ⟨S, hS, -⟩ := kdisc4.inv.1
  exact markRun_terminates_of (P := isUnshared) (f := markMtRc) (fun _ h => isUnshared_markMtRc h) hS
    (.inr rfl) (fun h => absurd h (by decide))
    fun _ _ _ ho' _ hb => by rw [kno_refs ho'] at hb; cases hb

/-- The call's start of `xX`'s marking from `ku3`, at `kQ₀`. -/
theorem hst3 : ∃ c p, OwnStepM A [] kQ₀ kQ khf c p ku3 sM3 := by
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  exact ⟨_, _, OwnStepM.markStart_of_private (A := A) (Ψ := []) (Q₀ := kQ₀) kdisc3 klaid3
    (GState.callIdle_nil rfl) kat3X xu (by decide) kMarkSet3 kpre fun x hx => by
      rw [hp x hx]
      exact ⟨by decide, fun h => kowned3.1 h.accessible, kowned3.2,
        GState.not_reserved_nil rfl _, GState.not_pendReach_nil rfl _⟩⟩

theorem kbusy3 : ¬ sM3.g.CallIdle := fun hi => by
  have := hi (ku3.markRecord khf 0x40 [0x40]) (by simp [RunState.markStart])
  simp [RunState.markRecord] at this

theorem kdiscM3 : Discipline kQ khf sM3 := by
  obtain ⟨_, _, h⟩ := hst3
  exact (h.discipline_mut (fun _ h => .inr h) kM kdisc3).2.1

/-! #### Another thread's increment of `w` at the busy state -/

theorem kV4_eq : kV (-4) = { kV (-3) with heap := (kV (-3)).heap.setRc 0x100 (incRefN (box (-3)).1.rc 1) } := by
  simp only [kV, BackedFixture.backedOf]
  congr 1
  · funext x
    by_cases e : x = 0x100
    · subst e; first | rfl | decide
    · by_cases e1 : x = 0x40
      · subst e1; rfl
      · simp [kl, LeanHeap.setRc, LeanHeap.ofList, List.lookup, e, beq_false_of_ne e,
          beq_false_of_ne e1]
  all_goals first | rfl | decide

theorem kwrites : WritesOnly (krd (-3)) (krd (-4)) 0x100 4 := fun x hx => by
  have e0 : xX.encode.length = 8 := by decide
  have e1 : (box (-3)).encode.length = 16 := by decide
  have e2 : (box (-4)).encode.length = 16 := by decide
  show readerOf (kl (-4)) x = readerOf (kl (-3)) x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, kl, List.find?, h]
  · have h0 : ¬ x < 64 + 8 := by omega
    by_cases h16 : x < 272
    · have key : ∀ y, y < 12 → readerOf (kl (-4)) (260 + y) = readerOf (kl (-3)) (260 + y) := by
        decide
      have := key (x - 260) (by omega)
      rwa [show 260 + (x - 260) = x by omega] at this
    · have h1 : ¬ x < 256 + 16 := by omega
      simp [readerOf, kl, List.find?, e0, e1, e2, h0, h1]

theorem kchanged {x : Nat} (hx : sM3.g.Changed sM4.g x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := sM4.g) (RunState.Laid.of_laid (s := sM3) (hf := khf) kwf3.laid).1
      (a := 0x100) rfl (by decide) kwrites hx with h | h
  · refine Classical.byContradiction fun e => h ?_
    show (kV (-4)).heap x = (kV (-3)).heap x
    rw [kV4_eq]; simp [LeanHeap.setRc, e]
  · exact h

theorem kmarkHeld4 (q : Nat) : sM4.g.markHeld q = 0 := by
  simp [GState.markHeld, RunState.markStart, RunState.markRecord, Marking.foreign, ku, kg]

theorem kwinHeld3 (q : Nat) : sM3.g.winHeld q = 0 := by
  simp [GState.winHeld, RunState.markStart, ku, kg]

theorem kwinHeld4 (q : Nat) : sM4.g.winHeld q = 0 := by
  simp [GState.winHeld, RunState.markStart, ku, kg]

theorem kpendHeld4 (q : Nat) : sM4.g.pendHeld q = 0 := GState.pendHeld_nil rfl q

theorem kprim : Prim A (fun _ => 0) (fun q => if q = 0x100 then 1 else 0) sM3.g sM4.g.V sM4.g.rd sM4.g.L := by
  have hp := Prim.incRefN (A := A) (s := sM3.g) (a := 0x100) (n := 1) (o := box (-3)) List.not_mem_nil rfl
    ⟨by decide, by decide⟩
    (countWordAt_ofList rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
      (by simp) (by decide))
    (fun _ _ _ => countApart_ofList (by decide) (by simp) (by decide)) (by decide)
    ⟨box (-3), rfl, kV4_eq, kwrites, by decide⟩
  have hL : sM3.g.L ++ List.replicate (incSkipped (box (-3)).1.rc 1) (InFlight.skippedInc 0x100) = sM4.g.L := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  exact hp

/-- **Another thread's `lean_inc_ref(w)` at the busy state is another
thread's step**: it changes `w` alone, which the other threads reach by
their reference (`OtherAccessible`: three references, the call's and the
frame's two). -/
theorem stepK : OtherStep A [] kQ khf (fun _ => 0) (fun q => if q = 0x100 then 1 else 0) sM3 sM4 := by
  refine ⟨.prim ⟨kprim, ?_, rfl, kinv4, rfl, rfl, rfl, rfl, rfl⟩, fun q => ?_, fun q => ?_, rfl,
    fun x hx => ?_, fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun x hr hch => ?_, fun _ h h' => absurd h h',
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · funext q
    show kheld 4 q = kheld 3 q + (if q = 0x100 then 1 else 0) - 0
    by_cases e1 : q = 0x40
    · subst e1; simp [heldOf, List.lookup]
    · by_cases e2 : q = 0x100
      · subst e2; simp [heldOf, List.lookup]
      · simp [heldOf, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2, e2]
  · have := ksum (h := 3) (by decide) q
    have h0 := kmarkHeld4 q
    show 0 + kmine q + khf q + sM4.g.markHeld q ≤ kheld 3 q
    omega
  · have := ksum (h := 3) (by decide) q
    show 0 + kmine q + khf q + sM4.g.markHeld q + sM4.g.pendHeld q +
        ([] : List InFlight).count (.incPending q) ≤
      kheld 3 q + min ((if q = 0x100 then 1 else 0) +
        (([] : List InFlight).count (.incPending q) - ([] : List InFlight).count (.incPending q)))
        (sM4.g.winHeld q - sM3.g.winHeld q)
    rw [kmarkHeld4, kpendHeld4, kwinHeld4, kwinHeld3, List.count_nil, Nat.sub_self, Nat.min_zero]
    omega
  · have hx' : x = 0x100 := by
      rcases hx with hx | hx
      · exact kchanged hx
      · by_cases e : x = 0x100
        · exact e
        · simp [e] at hx
    subst hx'
    exact .inr (.inl (.root (.inl (by decide))))
  · rw [kno_refs (n := -4) hx] at hy
    simp at hy
  · obtain rfl : x = 0x100 := kchanged hne
    cases ho; exact absurd hu (by decide)
  · rw [kno_refs (n := -4) ho'] at hlt
    simp at hlt
  · obtain ⟨r, hr, hxr⟩ := hr
    simp only [sM3, ku3, RunState.markStart, ku, kg, List.nil_append, List.mem_singleton] at hr
    subst hr
    simp only [RunState.markRecord, List.mem_singleton] at hxr
    subst hxr
    rcases hch with hc | ⟨z, hz⟩ | ⟨hD, -⟩
    · exact absurd (kchanged hc) (by decide)
    · exact absurd rfl hz
    · cases hD

/-- The increment keeps every object's block: a backed rely step. -/
theorem stepKB : OtherStepB A [] kQ khf (fun _ => 0) (fun q => if q = 0x100 then 1 else 0) sM3 sM4 :=
  ⟨stepK, GState.BackingKept.of_blocks_extent (by first | rfl | decide) fun x o o' ho ho' => by
    rcases kcases (n := -3) ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ho' <;> exact ⟨by decide, by decide⟩⟩

/-- What a restart carries at `ku3`, over its call state: the call reads
`w` of `Q₀`, at `-3`. -/
theorem krestart : RestartOK kQ₀ khf (fun _ => False) ku3 kcs3 where
  roots _ h := h.elim
  protect c _ hq o ho := by
    obtain rfl : c = 0x100 := hq
    cases ho; decide
  ranges c o ho := by
    rcases kcases (n := -3) ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide⟩
  backed := BackedFixture.backedOf_backed _

theorem kat_cs : ku3.At kcs3 :=
  ⟨rfl, rfl, rfl, fun _ => by simp [ku, kg, kcs3], fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

theorem ktoks3 : ku3.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ku, kg, BackedFixture.backedOf] at hb

/-- What a restart carries at the busy `sM3`, from `ku3`'s by the start. -/
theorem krunOKM3 : RunOK kQ₀ khf (fun _ => False) sM3 := by
  obtain ⟨_, _, h⟩ := hst3
  exact (GRun.runOK (R := OtherStepB A [] kQ khf) hRBx (fun _ h => .inr h) kM
    (.own ⟨h, .inr kbusy3⟩ (.done _)) kdisc3 (RunOK.of_restartOK krestart kat_cs)).2

/-- **`protect` has content at the increment**: the call reaches `w` by
its own reference, `w` of `Q₀`, and the increment changes `w`. -/
theorem protect_live : OwnedReach sM3.g.V.heap sM3.g.L (fun _ => True)
      (fun r => 0 < sM3.mine r ∨ (fun _ => False) r) 0x100 ∧ kQ₀ 0x100 ∧
    sM4.g.V.heap 0x100 ≠ sM3.g.V.heap 0x100 :=
  ⟨.root (.inl (by decide)), rfl, by decide⟩

/-- **`RunOK.other` across the increment**: what a restart carries at
`sM3`, `w` at `-3`, is carried at `sM4`, `w` at `-4`. -/
theorem runOK_stepK : RunOK kQ₀ khf (fun _ => False) sM4 :=
  krunOKM3.other (OtherStepPB.otherStepP stepKB) kdiscM3 (fun _ h => .inr h)
    (OtherStepPB.heapBacked stepKB krunOKM3.backed)

/-- **`xX`'s marking with another thread's increment of `w` inside it**:
the call's start from `ku3`, the increment at `sM3`, then the walk's
iterations and finish from `sM4` (`GRun.markSoloRun` from `ku4`), a
segment at the backed rely step ending at `xX` at `-2`, `w` at `-4`. -/
theorem segmentK : ∃ reqs τ, MarkSegmentR A [] kQ₀ kQ khf (OtherStepB A [] kQ khf) 0x40 reqs ku3 τ ∧
    τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) ∧ τ.g.V.heap 0x100 = some (box (-4)) := by
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨t, ht, hte⟩ := krun4
  obtain ⟨c₄, p₄, s₁, V, rd, K, hrun, hfin, hrq, hW, -⟩ :=
    GRun.markSoloRun (A := A) (Ψ := []) (Q₀ := kQ₀) kdisc4 klaid4 (GState.callIdle_nil rfl) kat4X
      (by decide) kMarkSet4 (fun x hx => by rw [hp x hx]; decide) ht hte
  obtain ⟨c, p, hst⟩ := hst3
  refine ⟨_, { ku4 with g := { ku4.g with V := V, rd := rd, L := ku4.g.L ++ K } },
    ⟨GState.callIdle_nil rfl, GState.callIdle_nil rfl, .inr ⟨_, _, _, _, _, _, sM3, s₁, hst, kbusy3,
      ⟨ku3.markRecord khf 0x40 [0x40], by simp [RunState.markStart], rfl, rfl⟩,
      .env stepKB (hrun.mono (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.elim)), hfin, hrq⟩⟩, ?_, ?_⟩
  · show V.heap 0x40 = _
    rw [hW.1]; decide
  · show V.heap 0x100 = _
    rw [hW.1]; decide

/-- **The segment with the increment inside keeps the discipline and
what a restart carries** (`MarkSegmentR.runOK`, its rely case at a
changed state). -/
example : ∃ reqs τ, MarkSegmentR A [] kQ₀ kQ khf (OtherStepB A [] kQ khf) 0x40 reqs ku3 τ ∧
    Discipline kQ khf τ ∧ RunOK kQ₀ khf (fun _ => False) τ := by
  obtain ⟨reqs, τ, hS, -⟩ := segmentK
  exact ⟨reqs, τ, hS, hS.runOK hRBx (fun _ h => .inr h) kM kdisc3 (RunOK.of_restartOK krestart kat_cs)⟩

/-- The lift's end: `xX` at `-2`, `w` at `-4`, the run idle. -/
abbrev FinK : RunState → CallState → Prop := fun τ _ =>
  τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) ∧ τ.g.V.heap 0x100 = some (box (-4)) ∧
    τ.g.CallIdle

/-- **The slow mark of `xX` at `Q₀ = {w}` lifts, and runs through
`segmentK`** (`IRun.iLiftsRLe_marks_ofDom`, `ILiftsR.run`): the mark is
ready (`MarkDom`: its `MarkSet`, `xX` alone, outside `Q₀`; the frame
holding `xX`), the restart `krestart`, and the lift runs through the
segment with the other thread's increment inside to a state at the
event's end. -/
theorem liftsK (E : RuntimeEnv A) : ∃ reqs V rd, ∃ c p τ,
    GRun (OwnStepM A [] kQ₀ kQ khf) (OtherStepB A [] kQ khf) c p ku3 τ ∧
      τ.At (kcs3.withView V rd) ∧ FinK τ (kcs3.withView V rd) ∧
      ILiftsR A [] kQ₀ kQ (fun _ => False) khf (OtherStepB A [] kQ khf) (fun _ => False) FinK ku3 kcs3
        [.mark 0x40 reqs V rd] := by
  obtain ⟨reqs, τ, hS, hτ1, hτ2⟩ := segmentK
  have hI : IRun E (fun _ => False) kcs3 [.mark 0x40 reqs τ.g.V τ.g.rd] (kcs3.withView τ.g.V τ.g.rd) :=
    MarkSegmentP.iRun_of_laid (hS.toP fun _ _ _ _ h => OtherStepPB.toOtherStepP h)
      (fun _ h => .inr h) kM kdisc3 klaid3 kat_cs (.inr (show 0 < kmine 0x40 by decide)) (.nil _)
  have hdom : MarkDom kQ₀ kcs3.view.heap 0x40 := .inr fun M hM x hx hq => by
    rw [kreach (n := -3) (hM.sound x hx)] at hq
    exact absurd hq (by decide)
  have hready : CallEvent.MarksAll (CallState.MarkReady kQ₀ kQ khf) kcs3
      [.mark 0x40 reqs τ.g.V τ.g.rd] :=
    ⟨.inr ⟨hdom, kM⟩, trivial⟩
  have hL : ILiftsR A [] kQ₀ kQ (fun _ => False) khf (OtherStepB A [] kQ khf) (fun _ => False) FinK
      ku3 kcs3 [.mark 0x40 reqs τ.g.V τ.g.rd] :=
    IRun.iLiftsRLe_marks_ofDom hRBx (fun _ h => .inr h) (by decide) hI hready trivial
      (fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view]; exact hτ1, by rw [hA'.view]; exact hτ2,
        hi (GState.callIdle_nil rfl)⟩)
      kat_cs kdisc3 klaid3 ktoks3 krestart (fun _ => GState.callIdle_nil rfl)
  have hE : IEnvStepsR A [] kQ₀ kQ (fun _ => False) khf (OtherStepB A [] kQ khf) ku3 kcs3
      [.mark 0x40 reqs τ.g.V τ.g.rd] :=
    ⟨τ, hS, rfl, rfl, fun _ _ _ => trivial⟩
  obtain ⟨c, p, τ', hrun, hA, hfin⟩ :=
    ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => .inr h) kM hI hL hE
      kat_cs kdisc3 klaid3 ktoks3
  exact ⟨reqs, τ.g.V, τ.g.rd, c, p, τ', hrun, hA, hfin, hL⟩

end LeanObjectModelTests.IRunBuildSlow
