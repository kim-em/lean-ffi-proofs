/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.LentMark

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

No fixture here has another thread's step inside the walk: the lifts
quantify over every segment at the rely step, but the only segment built
is the solo one.
-/

namespace LeanObjectModelTests.IRunBuildSlow

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnApply LeanObjectModelTests.LentMark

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

/-- **The slow mark of `xX` lifts at the backed rely step, and runs**
(`IRun.iLiftsRLe_marks_ofDom`, `ILiftsR.run`): at `xQ₀ = ∅` the mark is
ready (`MarkDom`, the frame holding `xX`), the restart is the one over
`xV` (`restartOKx`), and `Fin` holds at every end state carrying the
invariants at the mark's call state (its view `xX` at `-2`, idle as the
entry is). Through `segmentB` the lift runs to a state at the event's
end. -/
theorem liftsX (E : RuntimeEnv A) : ∃ reqs V rd, ∃ c p τ,
    GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStepB A [] xQ xhf) c p xs τ ∧
      τ.At (xcs.withView V rd) ∧ FinX τ (xcs.withView V rd) ∧
      ILiftsR A [] xQ₀ xQ (fun _ => False) xhf (OtherStepB A [] xQ xhf) (fun _ => False) FinX xs xcs
        [.mark 0x40 reqs V rd] := by
  obtain ⟨reqs, τ, hS, hτ⟩ := segmentB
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
  exact ⟨reqs, τ.g.V, τ.g.rd, c, p, τ', hrun, hA, hfin, hL⟩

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

def hs : RunState := ⟨⟨xV, xrd, xheld, [], [], [], [], [], [], []⟩, xheld, fun _ => False, fun _ => False⟩

def hcs : CallState := ⟨xV, xrd, xheld, [], []⟩

theorem hs_at : hs.g.V.heap 0x40 = some xX := rfl

theorem hs_at_cs : hs.At hcs :=
  ⟨rfl, rfl, rfl, fun _ => by simp [hs, hcs], fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

theorem hdisc : Discipline xQ hf0 hs where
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

end LeanObjectModelTests.IRunBuildSlow
