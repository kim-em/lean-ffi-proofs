/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.IRunBuild

/-!
# The restarts built with a fast-path mark (IRUN-BUILD-2a)

`tests/LeanObjectModelTests/IRunBuild.lean`'s `Ref.set` world: another
thread's `Ref.set` stores its reference to the shared `w` (`0x40`, of
`Q₀`) into the global ref, at `-2`; the call retains `w` (`-3`) and then
marks it (`lean_mark_mt(w)`, as `Ref.set` and `Task.spawn` do before
publishing). `w` is multi-threaded, so the mark takes the fast path
(`CallState.FastMark`): its walk skips the root, changing nothing
(`markRetM`), and its lift's segment is the empty one
(`MarkSegmentR.fast`). The run of the three events lifts at the backed
rely step `OtherStepB` through `IRun.iLiftsRLe_fast_ofDom`, its end idle
(`liftsM`), with no ref exchange, so no exchange domain is asked.
-/

namespace LeanObjectModelTests.IRunBuildFast

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.IRunBuild
open LeanObjectModelTests.RelySteps (box)

private abbrev A : AddrProfile := .aarch64_va48

/-- After the retain, `w` at `-3`. -/
theorem tR_heap40 :
    tR.view.heap 0x40 = some ({ (box (-2)).1 with rc := incRefN (box (-2)).1.rc 1 }, (box (-2)).2) :=
  rfl

/-- The call holds `w` after the retain. -/
theorem tR_held : 0 < tR.held 0x40 := by
  simp [tR, sR₀, sR, CallState.withView]

/-- `w` is shared: its mark is on the fast path. -/
theorem fastM : tR.FastMark 0x40 := .inr ⟨_, tR_heap40, by decide⟩

/-- `w` is live and shared, so no member of its (empty) `MarkSet` is an
external object. -/
theorem markPreM : MarkMtPre 0x40 tR.view := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [tR_heap40]; rfl), fun M hM c hc => ?_⟩
  obtain ⟨o, ho, hu⟩ := (hM.sound c hc).root_live
  rw [tR_heap40] at ho
  cases ho
  exact absurd hu (by decide)

/-- `lean_mark_mt(w)` on the shared `w` returns at once, marking nothing
and requesting nothing. -/
theorem markRetM : MarkRet tR.view.heap tR.bytes 0x40 [] tR.view.heap tR.bytes :=
  ⟨{ MarkWalk.start tR.view.heap 0x40 with todo := [] },
    .step (.skip rfl (.inr ⟨_, tR_heap40, by decide⟩)) (.refl _), rfl, rfl,
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩⟩

/-- The run: another thread's `Ref.set`, the call's retain of `w`, its
mark of `w`. -/
def evsM : List CallEvent := [.env (VK l₀) (readerOf l₀), .own tR, .mark 0x40 [] tR.view tR.bytes]

/-- The run's last call state: the retain's, the fast mark changing
nothing. -/
def uM : CallState := tR.withView tR.view tR.bytes

theorem runM (E : RuntimeEnv A) : IRun E GK sR evsM uM :=
  .env (.own (.retain readsR (by decide) incR)
    (.mark (.inr tR_held) (by decide) markPreM (fun _ => ⟨rfl, rfl⟩) markRetM (.nil _)))

/-- Each mark of the run on the fast path. -/
theorem fastsM : CallEvent.MarksAll CallState.FastMark sR evsM := ⟨fastM, trivial⟩

/-- **The run with its fast mark lifts** (`IRun.iLiftsRLe_fast_ofDom`)
at the backed rely step from before the set, its end idle: the mark
leaves the restart where it is, its segment the empty one. -/
theorem liftsM (E : RuntimeEnv A) :
    ILiftsR A [] QK QK (fun _ => False) hfK (OtherStepB A [] QK hfK) GK (fun τ _ => τ.g.CallIdle) σR sR
      evsM :=
  IRun.iLiftsRLe_fast_ofDom hRB (fun _ h => h) (by decide) (runM E) fastsM trivial
    (fun _ _ _ _ _ _ hi => hi (GState.callIdle_nil rfl))
    atR disc_R laidR (toks _ rfl rfl rfl) restartOKR (fun _ => GState.callIdle_nil rfl)

end LeanObjectModelTests.IRunBuildFast
