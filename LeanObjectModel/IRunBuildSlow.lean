/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.IRunBuildFast

/-!
# The restarts built with the call's marks on either path (IRUN-BUILD-2b)

IRUN-BUILD-2a (`IRunBuildFast.lean`) builds the restarts for runs whose
marks take `lean_mark_mt`'s fast path. Here a mark may take the slow
path: its root an object at an unshared count, the call's own walk
(`MarkSplit`'s start, iterations and finish) among other threads' steps,
its lift's segment (`MarkSegmentR`) a run through busy states, which are
not the lift's restart points. A busy state may still be at a call state
(`RunState.At` asks nothing of the call's markings); the lift restarts
only at the segment's idle end.

What a restart carries (`RestartOK`, stated at a call state) is restated
at run states alone (`RunOK`: what the call reaches by owning edges from
its references and its globals, in place of what it reads). At a call
state the run state is at, `RestartOK` gives `RunOK` (`RunOK.of_restartOK`),
and `RunOK` gives `RestartOK` under the discipline (`RunOK.restartOK`:
without it a stale slot could make an object at a positive count read but
not reached, so `RunOK`'s `protect` would not give `RestartOK`'s). It is
carried along each of the segment's steps with
the discipline:
- another thread's step (`RunOK.other`, `RestartOK.other`'s argument at
  run states, the backing by the rely step);
- the call's walk step (`RunOK.walk`): it changes the counts of the
  objects it marks alone, none of the walk's `Q₀` (`MarkSplit.heap_eq_of`),
  keeps every persistent object, the deletion list, the edges and the
  call's references, and each count it writes is in range and nonzero
  over the same body, extent and allocator blocks.

`MarkSegmentR.runOK` keeps the discipline along the segment with the
caller's frame holding what of `Q` the call's steps do not protect (`hM`,
`OwnStepM.discipline_mut`): a slow mark is asked it (`CallState.MarkReady`),
a fast one is not. That `hM` cannot be dropped from `MarkSegmentR.runOK`
is the fixtures' `hM_needed`: a segment marking a protected object the
frame does not hold ends outside the discipline. It does not show `hM`
necessary for each walk (one marking no such object keeps the
discipline without it).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **A mark the restarts are built for** from the call state `s`: on the
fast path (`CallState.FastMark`), or in the mark domain (`MarkDom`: its
`MarkSet` outside `Q₀`) with the caller's frame holding every object of
`Q` outside `Q₀` (the walk's steps keep the discipline so,
`OwnStepM.discipline_mut`). -/
def CallState.MarkReady (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (s : CallState) (w : Nat) : Prop :=
  s.FastMark w ∨ (MarkDom Q₀ s.view.heap w ∧ ∀ a, Q a → ¬ Q₀ a → 0 < hf a)

/-- **What a restart carries, at a run state**: `RestartOK` with what the
call reads replaced by what it reaches by owning edges from its
references and its globals, at the run state's heap. -/
structure RunOK (Q₀ : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop) (σ : RunState) : Prop where
  roots : ∀ g, G g → 0 < hf g ∨ (∃ o, σ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D
  protect : ∀ c, OwnedReach σ.g.V.heap σ.g.L (fun _ => True) (fun r => 0 < σ.mine r ∨ G r) c → Q₀ c →
    ∀ o, σ.g.V.heap c = some o → o.1.rc ≤ 0
  ranges : HeapRanges σ.g.V.heap
  backed : HeapBacked σ

section Slow

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop}

/-- `RestartOK` gives `RunOK` at the run state it is at: what the call
reaches by owning edges it reads (`OwnedReach.reads`). -/
theorem RunOK.of_restartOK {σ : RunState} {s : CallState} (hJ : RestartOK Q₀ hf G σ s) (hA : σ.At s) :
    RunOK Q₀ hf G σ := by
  refine ⟨fun g hg => (hJ.roots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ =>
      ⟨⟨o, by rw [hA.view]; exact ho, h0⟩, hD⟩,
    fun c hc hq o ho => hJ.protect c (OwnedReach.reads (by rw [hA.view]) (by rw [hA.mine]) hc) hq o
      (by rw [← hA.view]; exact ho),
    fun c o hc => hJ.ranges c o (by rw [← hA.view]; exact hc), ?_⟩
  unfold HeapBacked; rw [hA.view]; exact hJ.backed

/-- `RunOK` gives `RestartOK` at a call state the run state is at, under
the discipline: what the call reads it reaches by owning edges
(`CallState.Reads.ownedReach`). -/
theorem RunOK.restartOK {Pw : Nat → Prop} {σ : RunState} {s : CallState} (hJ : RunOK Q₀ hf G σ)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) : RestartOK Q₀ hf G σ s := by
  refine ⟨fun g hg => (hJ.roots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ =>
      ⟨⟨o, by rw [← hA.view]; exact ho, h0⟩, hD⟩,
    fun c hc hq o ho => hJ.protect c
      (CallState.Reads.ownedReach hd (by rw [hA.view]) (by rw [hA.mine]) hJ.roots hc).1 hq o
      (by rw [hA.view]; exact ho),
    fun c o hc => hJ.ranges c o (by rw [hA.view]; exact hc), ?_⟩
  have := hJ.backed
  unfold HeapBacked at this; rw [hA.view] at this; exact this

/-- **What a restart carries at run states, after another thread's
step** (`RestartOK.other`'s argument at run states): what the call
reaches after the step it reached before, or the other threads reached,
or an operation in flight exposed (`OtherStepP.reach_back_gen`); one of
`Q₀` it reached is at most at count 0 (`RunOK.protect`), one the threads
reach too (`DisciplineP.nonpos_of_accessible`), and the step keeps it so
(`OtherStepP.nonpos`). The globals stay rooted (`EnvStepP.persistent_fwd`),
every count in range (`OtherStepP.ranges`); the backing is the rely
step's. -/
theorem RunOK.other {Pw : Nat → Prop} {c p : Nat → Nat} {σ σ' : RunState} (hJ : RunOK Q₀ hf G σ)
    (h : OtherStepP A Ψ Q Pw hf c p σ σ') (hd : DisciplineP Q Pw hf σ) (hQ₀ : ∀ a, Q₀ a → Q a)
    (hB' : HeapBacked σ') : RunOK Q₀ hf G σ' := by
  have hsh := hd.deletions
  have hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, σ'.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ'.g.D :=
    fun g hg => (hJ.roots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ =>
      EnvStepP.persistent_fwd h.step hsh ho h0 hD
  refine ⟨hroots, fun x hreach hq o' ho' => ?_, h.ranges hJ.ranges, hB'⟩
  let F : Nat → Prop := OwnedReach σ.g.V.heap σ.g.L (fun _ => True) (fun r => 0 < σ.mine r ∨ G r)
  have hRd : ∀ {y z : Nat} {o : Obj}, F y → σ.g.V.heap y = some o →
      σ.g.L.count (.stale y z) < o.2.refs.count z → F z := fun hy ho hlt => .edge hy ho hlt trivial
  have hrt : ∀ r, (0 < σ'.mine r ∨ G r) → σ.g.V.heap r = none ∨ OtherAccessible hf σ r ∨
      F r ∨ (PendStep A c p σ.g σ'.g ∧ σ.g.PendReach r) := fun r hr' => by
    refine .inr (.inr (.inl (.root ?_)))
    rcases hr' with hr' | hg
    · rw [h.mine_eq] at hr'; exact .inl hr'
    · exact .inr hg
  have hback : σ.g.V.heap x = none ∨ OtherAccessible hf σ x ∨ F x ∨
      (PendStep A c p σ.g σ'.g ∧ σ.g.PendReach x) := by
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨-, hc0⟩ | hc
    · exact h.reach_back_gen hsh (h.unparked_of_unmark hmk) hRd hrt hreach
    · exact h.reach_back_gen hsh (fun q hq => by subst hc0; exact absurd hq (Nat.lt_irrefl 0)) hRd
        hrt hreach
    · refine .inr (.inr (.inl ((hc.reach_back hreach).trans_roots fun r hr' => .root ?_)))
      rcases hr' with hr' | hg
      · rw [h.mine_eq] at hr'; exact .inl hr'
      · exact .inr hg
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present x (hQ₀ x hq))
  have h0 : o.1.rc ≤ 0 := by
    rcases hback with hn | hoa | hrd | ⟨-, hpr⟩
    · rw [ho] at hn; cases hn
    · exact hd.nonpos_of_accessible (hQ₀ x hq) ho hoa.accessible
    · exact hJ.protect x hrd hq o ho
    · exact hd.nonpos_of_accessible (hQ₀ x hq) ho (GState.PendReach.accessible hd.pendWF hd.committed hpr)
  exact h.nonpos hd (hQ₀ x hq) ho h0 ho'

/-- **What a restart carries at run states, after a step of the call's
walk**: the walk at `Q₀` writes the counts of the objects it marks alone,
none of `Q₀` (`MarkSplit.heap_eq_of`), and keeps the edges and the
call's references (`OwnWalk.reach_roots`), so what of `Q₀` the call
reaches after it reached before, at the same count; a persistent object
is unmarked and the deletion list kept (`OwnWalk.persistent_root`'s
forward form, `MarkSplit.persistent_fwd`, `MarkSplit.kept`); every count
it writes is `markMtRc`'s, in range (`MarkSplit.ranges`) and nonzero (of
an unshared count), over the object's body, extent and allocator blocks
(`MarkWrites`: the view's blocks kept). -/
theorem RunOK.walk {c p : Nat → Nat} {σ σ' : RunState} (hJ : RunOK Q₀ hf G σ)
    (hw : OwnWalk A Q₀ hf c p σ σ') : RunOK Q₀ hf G σ' := by
  obtain ⟨N, hW⟩ := hw.step.writes
  have hV : σ'.g.V = { σ.g.V with heap := σ.g.V.heap.markRc N markMtRc } := hW.2.2.1.1
  refine ⟨fun g hg => (hJ.roots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ =>
      ⟨⟨o, hw.step.persistent_fwd ho h0, h0⟩, by rw [hw.step.kept.1]; exact hD⟩,
    fun x hreach hq o' ho' => ?_, hw.step.ranges hJ.ranges, fun x o' ho' h0 => ?_⟩
  · have hr := hw.reach_roots (roots := fun r => 0 < σ.mine r ∨ G r)
      (fun r hr => by rw [hw.mine] at hr; exact hr) hreach
    rw [hw.step.heap_eq_of hq] at ho'
    exact hJ.protect x hr hq o' ho'
  · by_cases hN : x ∈ N
    · obtain ⟨-, -, -, ⟨o, ho, hu, -⟩, -⟩ := hW.2.1 x hN
      have e : σ'.g.V.heap x = some ({ o.1 with rc := markMtRc o.1.rc }, o.2) := by
        rw [hV]; exact LeanHeap.markRc_of_mem hN ho
      rw [e] at ho'; cases ho'
      have hz : o.1.rc ≠ 0 := fun h => by
        rw [h] at hu
        exact absurd hu (by decide)
      exact AllocBacked.transfer (hJ.backed x o ho hz) rfl (Obj.extent_of_other o.2 rfl)
        fun n hn => by rw [hV]; exact hn
    · rw [hW.heap_eq hN] at ho'
      exact (hJ.backed x o' ho' h0).mono_blocks fun n hn => by rw [hV]; exact hn

/-- **A run of the call's busy walk steps and the rely's steps keeps what
a restart carries, and the discipline** (`MarkSegmentR.runOK`'s
induction): each walk step by `OwnStepM.discipline_mut` under `hM` and
`RunOK.walk`, each rely step by `OtherStepP.discipline` and `RunOK.other`,
its backing the rely step's. -/
theorem GRun.runOK {Pw : Nat → Prop} {R : RelyStep}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) {c p : Nat → Nat} {σ τ : RunState}
    (hr : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ (¬ a.g.CallIdle ∨ ¬ b.g.CallIdle))
      R c p σ τ) (hd : DisciplineP Q Pw hf σ) (hJ : RunOK Q₀ hf G σ) :
    DisciplineP Q Pw hf τ ∧ RunOK Q₀ hf G τ := by
  induction hr with
  | done => exact ⟨hd, hJ⟩
  | own hs _ ih =>
    exact ih (hs.1.discipline_mut hQ₀ hM hd).2.1 (hJ.walk (hs.1.walk_of_busy hs.2))
  | env hs _ ih =>
    obtain ⟨hO, hHB⟩ := hR _ _ _ _ hs
    exact ih (hO.discipline hd).2.1 (hJ.other hO hd hQ₀ (hHB hJ.backed))

/-- **A mark segment keeps what a restart carries, and the discipline**:
from an idle state of the discipline carrying `RunOK`, each of the
segment's steps keeps both, the call's busy walk steps
(`OwnStepM.walk_of_busy`, `OwnStepM.discipline_mut` under `hM`,
`RunOK.walk`) and the other threads' steps (each an `OtherStepP` one
keeping `HeapBacked`: `OtherStepP.discipline`, `RunOK.other`). -/
theorem MarkSegmentR.runOK {Pw : Nat → Prop} {R : RelyStep}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) {w : Nat} {reqs : List Nat}
    {σ τ : RunState} (hS : MarkSegmentR A Ψ Q₀ Q hf R w reqs σ τ) (hd : DisciplineP Q Pw hf σ)
    (hJ : RunOK Q₀ hf G σ) : DisciplineP Q Pw hf τ ∧ RunOK Q₀ hf G τ := by
  obtain ⟨-, -, ⟨-, -, rfl, -⟩ | ⟨_, _, _, _, _, _, s₀, s₁, hst, hb₀, -, hrun, hfin, -⟩⟩ := hS
  · exact ⟨hd, hJ⟩
  have hrunP := hrun.mono (fun _ _ _ _ h => h) fun _ _ _ _ h => (hR _ _ _ _ h).1
  have hr : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ (¬ a.g.CallIdle ∨ ¬ b.g.CallIdle))
      R _ _ σ τ :=
    .own ⟨hst, .inr hb₀⟩ ((hrun.mono (fun _ _ _ _ h => ⟨h.1, .inr h.2⟩) fun _ _ _ _ h => h).append
      (.own ⟨hfin, .inl (hrunP.busy_endP hb₀)⟩ (.done _)))
  exact hr.runOK hR hQ₀ hM hd hJ

variable {E : RuntimeEnv A} {Fin : RunState → CallState → Prop} {R : RelyStep}

/-- **The restarts of a run with ref exchanges and marks on either path,
built, for a premise `I` of the run's first state that idles the states
the lift passes through** (IRUN-BUILD-2b): `IRun.iRestartsRLe_fast_ofDomI`
with each mark ready (`CallState.MarkReady`): a fast one as there, a slow
one in the mark domain, `hM` given, after which every segment of its walk
among the rely's steps keeps the discipline and what a restart carries
(`MarkSegmentR.runOK`, from `RunOK.of_restartOK`), so at the segment's
end at the event's call state `RestartOK` again (`RunOK.restartOK`) and
the lift's conditions (`RestartOK.liftAtLe`); the segment's end is idle. -/
theorem IRun.iRestartsRLe_marks_ofDomI {Pw : Nat → Prop} {I : Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u) :
    (∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (I → τ.g.CallIdle) → Fin τ u) →
    CallEvent.MarksAll (CallState.MarkReady Q₀ Q hf) s evs →
    CallEvent.SwapsAll (SwapReadyDom A Ψ Q₀ Q Pw hf G) s evs →
    ∀ {σ : RunState}, σ.At s → DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK →
      RestartOK Q₀ hf G σ s → (I → σ.g.CallIdle) →
      ((∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) →
      IRestartsRLe A Ψ Q₀ Q Pw hf R G Fin σ s evs := by
  induction h with
  | nil s => intro hFin _ _ σ hA hd hl ht hJ hi _; exact hFin σ hd hl ht hA hJ hi
  | @own s t u evs hs _ ih =>
    intro hFin hfa hsw σ hA hd hl ht hJ hi hidle K₂ _ hd₂ hl₂ ht₂
    have hσ : σ.g.CallIdle := hidle ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have hnd := hs.nodup_next (κ := σ) (K := []) hA.raw hA.resv hA.nodup (by rw [e]; exact ht)
    exact ih hFin hfa hsw (hA.liftIn_next hnd) hd₂ hl₂ ht₂ (hJ.callStep hd hl ht hA hQ₀ hs) hi
      (fun _ => hσ)
  | @env s u V rd evs _ ih =>
    intro hFin hfa hsw σ hA hd _ _ hJ hi hidle c p σ' hO hV _ hd' hl' ht' hA'
    obtain ⟨hO', hHB⟩ := hR _ _ _ _ hO
    have hB' : V.Backed := by
      have hσ : HeapBacked σ := by unfold HeapBacked; rw [hA.view]; exact hJ.backed
      have := hHB hσ
      rw [← hV]; exact this
    have hJ' := hJ.other hA hO' hd hd' hQ₀ hA' hB'
    have keep : σ.g.CallIdle → σ'.g.CallIdle := fun hσ => GState.callIdle_of_filter (by
      rw [hO'.callMarks]
      exact List.filter_eq_nil_iff.mpr fun r hr => by simp [hσ r hr])
    exact ⟨fun _ _ _ => hJ'.liftAtLe hd' hl' hA' htop,
      ih hFin hfa hsw hA' hd' hl' ht' hJ' (fun hI => keep (hi hI))
        (fun ⟨e, he, hne⟩ => keep (hidle ⟨e, List.mem_cons_of_mem _ he, hne⟩))⟩
  | @mark s u w reqs V rd evs _ _ _ hfast _ _ ih =>
    intro hFin hfa hsw σ hA hd hl ht hJ hi hidle
    obtain ⟨hw, hfa'⟩ := hfa
    have hσ : σ.g.CallIdle := hidle ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩
    rcases hw with hw | ⟨hdom, hM⟩
    · obtain ⟨rfl, rfl⟩ := hfast hw
      refine ⟨hw.markDom hA, fun τ hS _ _ _ _ _ _ => ?_⟩
      obtain rfl := hS.fast hd hl hA hw
      exact ⟨fun _ _ _ => hJ.liftAtLe hd hl hA htop, ih hFin hfa' hsw hA hd hl ht hJ hi (fun _ => hσ)⟩
    · refine ⟨by rw [hA.view]; exact hdom, fun τ hS _ _ hd' hl' ht' hA' => ?_⟩
      have hτ : τ.g.CallIdle := hS.2.1
      have hJ' : RestartOK Q₀ hf G τ (s.withView V rd) :=
        ((hS.runOK hR hQ₀ hM hd (RunOK.of_restartOK hJ hA)).2).restartOK hA' hd'
      exact ⟨fun _ _ _ => hJ'.liftAtLe hd' hl' hA' htop,
        ih hFin hfa' hsw hA' hd' hl' ht' hJ' (fun _ => hτ) (fun _ => hτ)⟩
  | @refSwap s t u k x evs hs _ ih =>
    intro hFin hfa hsw σ hA hd hl ht hJ hi hidle
    obtain ⟨⟨hnq, hdom⟩, hsw'⟩ := hsw
    have hσ : σ.g.CallIdle := hidle ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩
    have hJ' := hJ.refSwap hs
    refine ⟨fun hq => ?_, hJ.roots, hdom σ hA hd hl ht hJ hσ, fun hd' hl' ht' hA' =>
      ⟨fun _ _ _ => hJ'.liftAtLe hd' hl' hA' htop, ih hFin hfa hsw' hA' hd' hl' ht' hJ' hi (fun _ => hσ)⟩⟩
    obtain ⟨o, b, ho, -⟩ := hs.heap
    by_cases h0 : o.1.rc ≤ 0
    · exact hnq ⟨o, ho, h0⟩ hq
    · exact h0 (hJ.protect x hs.reads hq o ho)

/-- **The restarts of a run with ref exchanges and marks on either path,
built** (IRUN-BUILD-2b): `IRun.iRestartsRLe_marks_ofDomI` at `I` the
idleness of `σ`, from a run state `σ` idle when any event is not another
thread's change (`hidle`, even if such changes come first), `Fin` at
every state at its last call state carrying what the run carries to its
end (`hFin`: of the discipline, laid out, with well-formed tokens,
carrying `RestartOK`, and idle if `σ` is; every such state, reached or
not). -/
theorem IRun.iRestartsRLe_marks_ofDom {Pw : Nat → Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hfa : CallEvent.MarksAll (CallState.MarkReady Q₀ Q hf) s evs)
    (hsw : CallEvent.SwapsAll (SwapReadyDom A Ψ Q₀ Q Pw hf G) s evs) {σ : RunState}
    (hFin : ∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (σ.g.CallIdle → τ.g.CallIdle) → Fin τ u)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    IRestartsRLe A Ψ Q₀ Q Pw hf R G Fin σ s evs :=
  IRun.iRestartsRLe_marks_ofDomI hR hQ₀ htop h hFin hfa hsw hA hd hl ht hJ id hidle

/-- **A run with ref exchanges and marks on either path lifts**
(IRUN-BUILD-2b): `IRun.iLiftsRLe` with neither its `LiftAtLe` premise nor
its `IRestartsRLe` one, from `IRun.iRestartsRLe_marks_ofDom`'s premises;
its raw blocks packable in a profile no wider than `2 ^ 48`. -/
theorem IRun.iLiftsRLe_marks_ofDom {Pw : Nat → Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hfa : CallEvent.MarksAll (CallState.MarkReady Q₀ Q hf) s evs)
    (hsw : CallEvent.SwapsAll (SwapReadyDom A Ψ Q₀ Q Pw hf G) s evs) {σ : RunState}
    (hFin : ∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (σ.g.CallIdle → τ.g.CallIdle) → Fin τ u)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    ILiftsR A Ψ Q₀ Q Pw hf R G Fin σ s evs := by
  have hC := CallGlobal.of_atP hd hl ht hA hJ.ranges
  refine IRun.iLiftsRLe (fun _ _ _ _ h => (hR _ _ _ _ h).1) hQ₀ h hA hd hl ht hidle
    (fun _ _ _ => hJ.liftAtLe hd hl hA htop) (fun _ b hb => ?_)
    (IRun.iRestartsRLe_marks_ofDom hR hQ₀ htop h hfa hsw hFin hA hd hl ht hJ hidle)
  have hp : b ∈ σ.g.V.pending := by rw [hA.view]; exact hC.raw_pending b hb
  obtain ⟨hn, hok, -⟩ := hl.2.2.1 b hp
  exact AddrProfile.packable_of_le htop hn hok.rangeOK

/-- **The restarts of a run with ref exchanges and marks on either path,
built** (IRUN-BUILD-2b): `IRun.iRestartsRLe_marks_ofDom` with each
exchange's domain from what it leaves the call (`SwapReady`). -/
theorem IRun.iRestartsRLe_marks {Pw : Nat → Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hfa : CallEvent.MarksAll (CallState.MarkReady Q₀ Q hf) s evs)
    (hsw : CallEvent.SwapsAll (SwapReady A Ψ Q₀ Q Pw hf G) s evs) {σ : RunState}
    (hFin : ∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (σ.g.CallIdle → τ.g.CallIdle) → Fin τ u)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    IRestartsRLe A Ψ Q₀ Q Pw hf R G Fin σ s evs :=
  IRun.iRestartsRLe_marks_ofDom hR hQ₀ htop h hfa
    (h.swapsAll_of (fun _ _ _ _ he hp => SwapReady.dom he hp) hsw) hFin hA hd hl ht hJ hidle

/-- **A run with ref exchanges and marks on either path lifts**
(IRUN-BUILD-2b): `IRun.iLiftsRLe_marks_ofDom` with each exchange's domain
from what it leaves the call (`SwapReady`). -/
theorem IRun.iLiftsRLe_marks {Pw : Nat → Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hfa : CallEvent.MarksAll (CallState.MarkReady Q₀ Q hf) s evs)
    (hsw : CallEvent.SwapsAll (SwapReady A Ψ Q₀ Q Pw hf G) s evs) {σ : RunState}
    (hFin : ∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (σ.g.CallIdle → τ.g.CallIdle) → Fin τ u)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    ILiftsR A Ψ Q₀ Q Pw hf R G Fin σ s evs :=
  IRun.iLiftsRLe_marks_ofDom hR hQ₀ htop h hfa
    (h.swapsAll_of (fun _ _ _ _ he hp => SwapReady.dom he hp) hsw) hFin hA hd hl ht hJ hidle

end Slow

end LeanObjectModel
