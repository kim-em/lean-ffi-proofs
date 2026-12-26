/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelInterleaved
public import LeanObjectModel.DelPhaseBytes
public import LeanObjectModel.SeqWF
public import LeanObjectModel.RelyBacked

/-!
# The call's deletion along interleaved runs: the phase (DEL-INTERLEAVED-PHASE)

Not trusted (docs/TRUST.md, *Not trusted*): lemmas over the merged
definitions, no definition of a step or a run changed.

- **Allocator backing along a run** (ASSUMED-BACKING's opt-in route):
  `HeapBacked` is carried by another thread's split edge that keeps its
  survivors backed (`OtherStepT.heapBacked`: `GState.BackingKept` of the
  edge, a premise of the result, as ASSUMED-BACKING specifies for results
  over `GRunS.SeqOn`; `OtherStepT` admits `EnvStepX.assumed`, whose private
  rewrite need not keep it), and by every deletion step
  (`DelStep.heapBacked`).
- **The cut invariant** (`PhaseCut`): the discipline at the writer index,
  the layout but for exempt arrays each held by the call exclusively, the
  tokens, and the phase's facts (`PhaseFacts`): at an open release the
  opening facts (`RelOpen`, which `OpenCert.relOpen` derives from the
  opening certificate and the record's target shared, a premise that
  `SeqR.open_shared` supplies for an opening stretch seeded with the
  discipline at the certificate's entry); during the call's deletion its structure and the
  ledger bound (`DelPhaseInv`), its open child record well formed
  (`RecordOKAt`), its remaining reach public (`RunPublic`) and the bytes
  its steps read of the run's nodes (`RunBytes`: the active node's from
  its cursor, the queued nodes' and their links; a child's count word is
  not among them).
- **Along every edge**: the call's own (`PhaseCut.own`: a base edge with
  its layout obligations `OwnLayOb`; the split start, its release record
  closed as another thread's step, `RunState.dropRel`, then a deletion
  step, `OwnDelStart.otherStepP`; a loop step and the exit, each another
  thread's deletion step in the discipline, `DelStep.otherStepP_frame`),
  and the other threads' (`PhaseCut.env`).
- **Along a run** (`SeqRD.phase`, at every cut `SeqRD.phase_cut`, with no
  exempt array `SeqRD.phase_cut_nil`), from the opening cut
  (`PhaseCut.of_open`, `PhaseCut.of_idle`); the record invariant follows
  (`PhaseCut.recordJ`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Allocator backing -/

section Backing

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat}

/-- **A deletion step keeps a backed heap backed**: it makes no object,
frees only, and changes counts by a drop (`DelMove`), which keeps a
persistent count persistent; the survivors keep their blocks
(`DelStep.backFwd`). -/
theorem DelStep.heapBacked {s s' : RunState} (h : DelStep A c s.g s'.g) (hB : HeapBacked s) :
    HeapBacked s' := by
  intro x o' hx' hrc
  obtain ⟨o, hx, hb⟩ := h.backFwd x o' hx'
  refine hb (hB x o hx fun h0 => hrc ?_)
  rcases h.heap x with e | ⟨o₁, rc', h₁, h₂, hm⟩ | e
  · rw [e, hx] at hx'; cases hx'; exact h0
  · rw [hx] at h₁; cases h₁
    rw [h₂] at hx'; cases hx'
    rcases hm with hm | ⟨-, hlt, -⟩
    · simp only [decRef, h0] at hm
      simp at hm
      exact hm.symm
    · omega
  · rw [e] at hx'; cases hx'

/-- **Another thread's split step keeping its survivors backed keeps a
backed heap backed** (ASSUMED-BACKING's carry over `OtherStepT`): through
its legacy image (`EnvStepX.legacy`), one `EnvStepP` step (new objects at
a nonzero count backed, `EnvStepP.fresh_backed`; a persistent survivor
staying persistent, `EnvStepP.zero_keep`), or one followed by a retired
check record, which keeps the view, or a writer's partial landing, which
makes no object and keeps whether a count is 0 (`WriterLand.heap_back`).
The survivors' backing is the edge's `GState.BackingKept`, a premise. -/
theorem EnvStepX.heapBacked {s s' : RunState} (h : EnvStepX A Ψ Q P hf c p s.g s'.g)
    (hB : HeapBacked s) (hk : s.g.BackingKept s'.g) : HeapBacked s' := by
  intro x o' hx' hrc
  rcases h.legacy with hP | ⟨g₂, t, a, hP, -, -, -, e, -⟩ | ⟨t, w, a, k, -, hl⟩
  · cases hx : s.g.V.heap x with
    | none => exact hP.fresh_backed hx hx' hrc
    | some o =>
      have h0 : o.1.rc ≠ 0 := fun h0 => hrc (hP.zero_keep hx h0 hx')
      exact hk x o o' hx hx' (hB x o hx h0)
  · have hV : s'.g.V = g₂.V := by rw [e]
    have hx₂ : g₂.V.heap x = some o' := by rw [← hV]; exact hx'
    cases hx : s.g.V.heap x with
    | none => rw [hV]; exact hP.fresh_backed hx hx₂ hrc
    | some o =>
      have h0 : o.1.rc ≠ 0 := fun h0 => hrc (hP.zero_keep hx h0 hx₂)
      exact hk x o o' hx hx' (hB x o hx h0)
  · obtain ⟨o, hx, -, hz, -⟩ := hl.heap_back hx'
    exact hk x o o' hx hx' (hB x o hx fun h0 => hrc (hz.mpr h0))

/-- `EnvStepX.heapBacked` at another thread's split edge. -/
theorem OtherStepT.heapBacked {t : Nat} {cw : Nat → Prop} {s s' : RunState}
    (h : OtherStepT A Ψ Q P t cw hf c p s s') (hB : HeapBacked s)
    (hk : s.g.BackingKept s'.g) : HeapBacked s' :=
  h.step.heapBacked hB hk

/-! ### The call's own steps keep a backed heap backed -/

/-- **A step's moves keeping backing** (not trusted: a proof device): the
survivors' backing kept (`GState.BackingKept`), each new object at a
nonzero count backed, and a persistent survivor persistent. -/
def GState.BackStep (g g' : GState) : Prop :=
  g.BackingKept g' ∧
    (∀ x o', g.V.heap x = none → g'.V.heap x = some o' → o'.1.rc ≠ 0 → AllocBacked g'.V x o') ∧
    ∀ x o o', g.V.heap x = some o → o.1.rc = 0 → g'.V.heap x = some o' → o'.1.rc = 0

/-- A step keeping backing carries the seed. -/
theorem HeapBacked.of_backStep {s s' : RunState} (hB : HeapBacked s) (h : s.g.BackStep s'.g) :
    HeapBacked s' := by
  obtain ⟨hk, hfr, hz⟩ := h
  intro x o' hx' hrc
  cases hx : s.g.V.heap x with
  | none => exact hfr x o' hx hx' hrc
  | some o => exact hk x o o' hx hx' (hB x o hx fun h0 => hrc (hz x o o' hx h0 hx'))

/-- `GState.BackStep` reads the views alone. -/
theorem GState.BackStep.congr {g g' g₂ : GState} (h : g.BackStep g₂) (e : g'.V = g₂.V) :
    g.BackStep g' := by
  obtain ⟨hk, hfr, hz⟩ := h
  refine ⟨fun x o o' ho ho' hb => ?_, fun x o' hx hx' hrc => ?_, fun x o o' ho h0 ho' => ?_⟩
  · rw [e] at ho' ⊢; exact hk x o o' ho ho' hb
  · rw [e] at hx' ⊢; exact hfr x o' hx hx' hrc
  · rw [e] at ho'; exact hz x o o' ho h0 ho'

/-- An `EnvStepP` step keeping its survivors backed is a `GState.BackStep`. -/
theorem EnvStepP.backStep {g g' : GState} (h : EnvStepP A Ψ Q P hf c p g g')
    (hk : g.BackingKept g') : g.BackStep g' :=
  ⟨hk, fun _ _ hx hx' hrc => h.fresh_backed hx hx' hrc, fun _ _ _ ho h0 ho' => h.zero_keep ho h0 ho'⟩

/-- A move the allocator records follow forward (`AllocView.BackFwd`), a
persistent survivor staying persistent, is a `GState.BackStep`: it makes
no object. -/
theorem GState.BackStep.of_backFwd {g g' : GState} (hb : g.V.BackFwd g'.V)
    (hz : ∀ x o o', g.V.heap x = some o → o.1.rc = 0 → g'.V.heap x = some o' → o'.1.rc = 0) :
    g.BackStep g' :=
  ⟨hb.backKeep, fun x o' hx hx' _ => (by
    obtain ⟨_, h₁, -⟩ := hb x o' hx'; rw [hx] at h₁; cases h₁), hz⟩

theorem EnvPrim.backStep {g g' : GState} (h : EnvPrim A c p g g') : g.BackStep g' :=
  (EnvStepP.prim (Ψ := []) (Q := fun _ => False) (P := fun _ => False) (hf := fun _ => 0) h).backStep h.1.backKeep

theorem EnvStale.backStep {g g' : GState} (h : EnvStale A c p g g') : g.BackStep g' := by
  refine (EnvStepP.stale (Ψ := []) (Q := fun _ => False) (P := fun _ => False) (hf := fun _ => 0) h).backStep ?_
  obtain ⟨g₁, hp, ha, -⟩ := h
  exact hp.1.backKeep.trans_fwd ha.backFwd

theorem PendStep.backStep {g g' : GState} (h : PendStep A c p g g') : g.BackStep g' := by
  refine ⟨h.backingKept, fun x o' hx hx' _ => ?_, fun x o o' ho h0 ho' => ?_⟩
  · have none_of : g'.V.heap x = g.V.heap x → False := fun e => by rw [e, hx] at hx'; cases hx'
    rcases h.rcMove_or with hm | ⟨w, hd, cap, xs, -, hw, -, he⟩ |
        ⟨y, hd, size, v, v', hy, -, -, he, -⟩ | ⟨t, a, oa, -, ha, -, -, -, he, -⟩
    · have := hm.1 x hx id; rw [hx'] at this; cases this
    · by_cases e : x = w.dst
      · rw [e, hw] at hx; cases hx
      · exact (none_of (he x e)).elim
    · by_cases e : x = y
      · rw [e, hy] at hx; cases hx
      · exact (none_of (he x e)).elim
    · by_cases e : x = a
      · rw [e, ha] at hx; cases hx
      · exact (none_of (he x e)).elim
  · obtain ⟨o₁, h₁, h₂⟩ := h.persistent_fwd ho h0
    rw [ho'] at h₁; cases h₁; exact h₂

theorem CheckedLand.backStep {t a n : Nat} {g g' : GState} (h : CheckedLand A t a n g g') :
    g.BackStep g' := by
  obtain ⟨g₂, hs, -, -, e⟩ := h.envStale
  exact (EnvStale.backStep hs).congr (by rw [e])

theorem WriterLand.backStep {t : Nat} {w : EdgeWriter} {a k : Nat} {g g' : GState}
    (h : WriterLand A t w a k g g') : g.BackStep g' := by
  obtain ⟨-, g₁, hcl, hV, -⟩ := h
  exact (CheckedLand.backStep hcl).congr hV

theorem DelStep.backStep {g g' : GState} (h : DelStep A c g g') : g.BackStep g' := by
  refine .of_backFwd h.backFwd fun x o o' hx h0 hx' => ?_
  rcases h.heap x with e | ⟨o₁, rc', h₁, h₂, hm⟩ | e
  · rw [e, hx] at hx'; cases hx'; exact h0
  · rw [hx] at h₁; cases h₁
    rw [h₂] at hx'; cases hx'
    rcases hm with hm | ⟨-, hlt, -⟩
    · simp only [decRef, h0] at hm
      simp at hm
      exact hm.symm
    · omega
  · rw [e] at hx'; cases hx'

/-- **A legacy own step keeps a backed heap backed**: its kind is an
`EnvStep` one (`OwnStepM.envStep_some`), no `assumed` one, so its new
objects are backed and its persistent survivors persistent; its
survivors keep their blocks, extents and backing classes, each kind as
`EnvStepP.backingKept_or_assumed` has it. -/
theorem OwnStepM.backStep {Qm : Nat → Prop} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') : s.g.BackStep s'.g := by
  obtain ⟨Q', he⟩ := h.envStep_some
  refine he.backStep ?_
  cases h with
  | prim step => exact step.1.backKeep
  | alloc step => exact step.backingKept
  | update step => exact .of_set step.view step.obj step.act.extent step.act.someBlock
  | thunk obj write _ _ _ _ _ _ view =>
    exact .of_set view obj (SlotWrite.extent write) write.someBlock
  | refx hrefx =>
    exact .of_set hrefx.view hrefx.obj (SlotWrite.extent hrefx.write) hrefx.write.someBlock
  | walk step =>
    obtain ⟨N, hW⟩ := step.writes
    exact hW.2.2.1.backFwd.backKeep

theorem GState.BackStep.refl (g : GState) : g.BackStep g :=
  ⟨.refl g, fun x o' hx hx' _ => (by rw [hx] at hx'; cases hx'), fun x o o' ho h0 ho' => by
    rw [ho] at ho'; cases ho'; exact h0⟩

/-- **The call's split own step keeps a backed heap backed**, each arm as
its relation: a primitive (`EnvPrimX.envPrim`), an allocator step, the
legacy arms (`OwnStepM.backStep`), a check, a writer's step or a
writer's settling (`PendStep`), a checked landing, a writer's landing, a
stale skip, a get window's step (`PendStepX`). -/
theorem OwnStepS.backStep {Qm : Nat → Prop} {tid : Nat} {cw : Nat → Prop} [DecidablePred cw]
    {s s' : RunState} (h : OwnStepS A Ψ Q Qm tid cw hf c p s s') : s.g.BackStep s'.g := by
  cases h with
  | prim step => exact step.envPrim.backStep
  | alloc step _ _ _ _ _ _ _ marks _ pend =>
    exact (EnvStepP.alloc (Ψ := Ψ) (Q := Q) (P := fun _ => False) (hf := hf) step marks pend).backStep
      step.backingKept
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact (OwnStepM.update step own priv consumed mine mineTok hfTok idle keeps).backStep
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact (OwnStepM.thunk (Ψ := Ψ) (Qm := Qm) obj write isThunk shared notQ notD noStale reach view
      consumedEq producedEq consumed consumedHeld mine held publish ledger D dels raw resv marks
      writes objAt stutter mineTok hfTok idle pend).backStep
  | refx h => exact (OwnStepM.refx h).backStep
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact (OwnStepM.walk (Ψ := Ψ) (Qm := Qm) step others calls one mine mineTok hfTok c0 p0).backStep
  | check step => exact step.toPendStep.backStep
  | land step => exact step.backStep
  | staleSkip step => exact step.envStale.backStep
  | writer step => exact step.toPendStep.backStep
  | writerSettle step => exact step.resolve.backStep
  | writerLand step => exact step.backStep
  | get g =>
    obtain ⟨_, _, hs⟩ := g.step
    exact hs.toPendStep.backStep

/-- **The call's release step keeps a backed heap backed**: its check
keeps the view, its nonfinal landing is a count write on an object at a
count below `-1` (`RcUpdate`), its final one the whole drop
(`DecRefCold`: the survivors' blocks kept, `DropBy.backFwd`, no object
made and a persistent one left as it is, `DecRefCold.rcMove`). -/
theorem OwnRel.backStep {tid : Nat} {W : List Nat} {act : RelAct} {s s₁ : RunState}
    (h : OwnRel A tid hf W act c p s s₁) : s.g.BackStep s₁.g := by
  cases h with
  | check _ _ _ _ _ _ _ _ V => exact (GState.BackStep.refl s.g).congr V
  | @commit _ _ a o _ _ _ obj _ hi _ _ update =>
    refine .of_backFwd update.backFwd fun x ox ox' hx h0 hx' => ?_
    obtain ⟨o₁, h₁, hV, -, -⟩ := update
    rw [hV] at hx'
    simp only [LeanHeap.setRc_apply] at hx'
    split at hx'
    · next e => subst e; rw [obj] at hx; cases hx; omega
    · rw [hx] at hx'; cases hx'; exact h0
  | final _ _ _ _ cold =>
    refine .of_backFwd (DropBy.backFwd cold) fun x ox ox' hx h0 hx' => ?_
    have := (DecRefCold.rcMove cold).2.1 x ox hx h0
    rw [this, hx] at hx'; cases hx'; exact h0

/-- **The call's own edge, with its deletion, keeps a backed heap
backed**: a release phase's (`OwnStepS.backStep`, `OwnRel.backStep`) or a
deletion step's (`DelStep.backStep`). -/
theorem OwnE_RD.backStep {Q₀ : Nat → Prop} {tid : Nat} {W : List Nat} {φ φ₁ : PhaseRD}
    {s s₁ : RunState} (step : OwnE_RD A Ψ Q₀ Q tid hf W φ c p s s₁ φ₁) : s.g.BackStep s₁.g := by
  rcases step with ⟨_, _, -, -, ⟨-, -, hs⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, -, -, hr | hr⟩⟩ |
      ⟨_, _, _, -, -, hs⟩ | ⟨_, _, _, -, -, -, -, hl⟩ | ⟨_, _, -, -, -, -, hfin⟩
  · exact OwnStepS.backStep hs
  · exact hr.backStep
  · exact hr.backStep
  · exact hr.backStep
  · cases hs with
    | start _ _ _ _ step => exact step.toDelStep.backStep
  · obtain ⟨-, -, -, hstep, -⟩ := hl
    exact hstep.toDelStep.backStep
  · obtain ⟨hstep, -⟩ := hfin
    exact hstep.toDelStep.backStep

end Backing

/-! ## Allocator backing along a run -/

section BackingRun

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **Allocator backing along the call's sequenced release with its
deletion** (ASSUMED-BACKING's opt-in route): from a `HeapBacked` seed at
the run's entry, with `GState.BackingKept` of each of the other threads'
edges of the run as a premise (the edge named by its place in the trace),
`HeapBacked` holds where the run ends. The call's own edges keep it
(`OwnE_RD.backStep`), the other threads' through their `BackingKept`
(`OtherStepT.heapBacked`): `OtherStepT` itself admits `EnvStepX.assumed`,
whose private rewrite need not keep it. -/
theorem SeqRD.heapBacked {W : List Nat} {φ φₑ : PhaseRD} {s : RunState} {tr : List RunStep}
    (h : SeqRD A Ψ Q₀ Q P tid hf W φ s tr φₑ) (hB : HeapBacked s)
    (hk : ∀ (pre post : List RunStep) (c p : Nat → Nat) (u₁ : RunState),
      tr = pre ++ ⟨false, c, p, u₁⟩ :: post → (RunStep.last s pre).g.BackingKept u₁.g) :
    HeapBacked (RunStep.last s tr) := by
  induction h with
  | done => exact hB
  | @own W φ φ₁ φₑ c p s s₁ tr step _ _ _ _ ih =>
    exact ih (hB.of_backStep step.backStep) fun pre post c' p' u₁ e =>
      hk (⟨true, c, p, s₁⟩ :: pre) post c' p' u₁ (by rw [e, List.cons_append])
  | @env W φ φ₁ φₑ c p s s₁ tr step _ _ ih =>
    exact ih (step.heapBacked hB (hk [] tr c p s₁ rfl)) fun pre post c' p' u₁ e =>
      hk (⟨false, c, p, s₁⟩ :: pre) post c' p' u₁ (by rw [e, List.cons_append])

/-- **Allocator backing at every cut** (`SeqRD.heapBacked` on each
prefix, `GRunS.SeqOn.append_iff`). -/
theorem SeqRD.heapBacked_cut {W : List Nat} {φ φₑ : PhaseRD} {s : RunState}
    {tr₁ tr₂ : List RunStep} (h : SeqRD A Ψ Q₀ Q P tid hf W φ s (tr₁ ++ tr₂) φₑ)
    (hB : HeapBacked s)
    (hk : ∀ (pre post : List RunStep) (c p : Nat → Nat) (u₁ : RunState),
      tr₁ ++ tr₂ = pre ++ ⟨false, c, p, u₁⟩ :: post → (RunStep.last s pre).g.BackingKept u₁.g) :
    HeapBacked (RunStep.last s tr₁) := by
  obtain ⟨φₘ, h₁, -⟩ := GRunS.SeqOn.append_iff.mp h
  exact SeqRD.heapBacked h₁ hB fun pre post c p u₁ e =>
    hk pre (post ++ tr₂) c p u₁ (by rw [e, List.append_assoc, List.cons_append])

end BackingRun

/-! ## The discipline across the call's own deletion steps -/

section OwnDisc

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf : Nat → Nat}

/-- **What the call or its caller holds unshared is not reached from the
deletion list** (`RunState.ThreadLocalS`): `DelStep.otherStep`'s `hst`. -/
theorem DisciplineS.unshared_delAccess {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) :
    ∀ x o, s.g.V.heap x = some o → isUnshared o.1.rc = true → DelAccess s x →
      s.mine x + hf x = 0 := fun x o hx hu hdel => by
  refine Classical.byContradiction fun hne => ?_
  have hca : CallAccessible hf s x := .root (.inl (by omega))
  exact (hd.threadLocal x o (.inl hca) hx hu).2 hdel

/-- An `OtherStep` deletion step is one at any run index: its step is
`EnvStepP.del`, which reads no write permission. -/
theorem OtherStep.toP_del {Pw : Nat → Prop} {c : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c (fun _ => 0) s s') (hdl : DelStep A c s.g s'.g)
    (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmk : s'.g.marks = s.g.marks.map (Marking.unmark s'.g.D)) (hpd : s'.g.pend = s.g.pend) :
    OtherStepP A Ψ Q Pw hf c (fun _ => 0) s s' :=
  { h with step := .del hdl hraw hresv hmk hpd }

/-- **A deletion step of the call's keeps the discipline**, given that it
keeps the operations' lenders (`GState.PendKept`): it is another thread's
step (`DelStep.otherStep`: the call's references, its caller's and the
markings' parked ones beside the reference it consumes, `hc`, `hcQ`;
an unshared object the call holds is not reached from the deletion list,
`DisciplineS.unshared_delAccess`; the tokens' bytes kept, each a pending
block, `DelStep.pendKept`), so `DisciplineS.otherStepP` applies, the
writers kept with the operations in flight. -/
theorem DelStep.otherStepP_call {W : List Nat} {c : Nat → Nat} {X : Nat → Prop} {s s' : RunState}
    (h : DelStep A c s.g s'.g) (hd : DisciplineS Q P hf W s)
    (hlay : s.g.V.LaidOff A X s.g.rd) (htk : s.g.TokensOK)
    (hc : ∀ q, c q + s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q)
    (hm : s'.mine = s.mine) (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmk : s'.g.marks = s.g.marks.map (Marking.unmark s'.g.D)) (hpd : s'.g.pend = s.g.pend)
    (hpk : s.g.PendKept s'.g) :
    OtherStepP A [] Q P hf c (fun _ => 0) s s' := by
  have hO : OtherStep A [] Q hf c (fun _ => 0) s s' :=
    h.otherStep hd.inv hd.deletions hlay (fun q => by have := hc q; omega) hc hm
      hd.unshared_delAccess hraw hresv hmt hht
      (fun b hb => ⟨by rw [hraw, hresv], by rw [h.pending_eq], fun x h1 h2 =>
        h.pendKept hlay b (htk.2.1 b (hd.tokens.2 b hb)) x h1 h2⟩)
      hmk hd.reservedLive hd.reservedPrivate hd.pendingEdge
      (fun r hr hb => hd.marked r hr (hd.callMark r hr hb).1) hpd hpk
  exact hO.toP_del (Pw := P) h hraw hresv hmk hpd

/-- `DelStep.otherStepP_call`'s step keeps the discipline
(`DisciplineS.otherStepP`, the writers kept with the operations in
flight). -/
theorem DelStep.disc {W : List Nat} {c : Nat → Nat} {X : Nat → Prop} {s s' : RunState}
    (h : DelStep A c s.g s'.g) (hd : DisciplineS Q P hf W s)
    (hlay : s.g.V.LaidOff A X s.g.rd) (htk : s.g.TokensOK)
    (hc : ∀ q, c q + s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q)
    (hm : s'.mine = s.mine) (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmk : s'.g.marks = s.g.marks.map (Marking.unmark s'.g.D)) (hpd : s'.g.pend = s.g.pend)
    (hpk : s.g.PendKept s'.g) (hcw : s'.callWin = s.callWin) :
    DisciplineS Q P hf W s' :=
  (hd.otherStepP (h.otherStepP_call hd hlay htk hc hm hmt hht hraw hresv hmk hpd hpk)
    (fun w _ => by rw [hpd]) hcw fun _ _ _ _ => by rw [hpd]).2.1

/-- **A deletion step keeps the operations' lenders**, given that no
object it takes onto the deletion list is one of theirs (`hnew`): what an
operation keeps is off the list (`PendingOp.OK.keptAt_notD`), so the step
frees none of it (`DelStep.freed`), keeps its body (`DelStep.body`), moves
its count by a drop, which keeps a persistent count and makes none
(`DelMove`), and changes no `stale` entry of it (`DelStep.ledger`: a new
`stale` entry is from an object being deleted). -/
theorem DelStep.pendKept_of {c : Nat → Nat} {g g' : GState} (h : DelStep A c g g')
    (hsh : g.DelShape) (hok : ∀ op ∈ g.pend, op.OK g)
    (hnew : ∀ op ∈ g.pend, ∀ y ∈ op.keptAt g', y ∈ g'.D → y ∈ g.D) : g.PendKept g' := by
  intro op hop y hy o ho
  have hyD := (hok op hop).keptAt_notD hy
  cases e : g'.V.heap y with
  | none => exact absurd (h.freed hsh ho e) hyD
  | some o' =>
    have hmove : o'.1.rc = o.1.rc ∨ DelMove o.1.rc o'.1.rc := by
      rcases h.heap y with e' | ⟨o₁, rc', h₁, h₂, hm⟩ | e'
      · rw [e', ho] at e; cases e; exact .inl rfl
      · rw [ho] at h₁; cases h₁; rw [h₂] at e; cases e; exact .inr hm
      · rw [e'] at e; cases e
    have hz : o.1.rc = 0 ↔ o'.1.rc = 0 := by
      rcases hmove with e' | hm
      · rw [e']
      · rcases hm with hm | ⟨-, hlt, he⟩
        · constructor
          · intro h0; simp only [decRef, h0] at hm; simp at hm; exact hm.symm
          · intro h0; rw [h0] at hm; exact decRef_eq_zero hm
        · constructor <;> intro <;> omega
    refine ⟨⟨o', rfl, h.body ho e, hz.mp, fun _ h0 => hz.mpr h0⟩, fun hy' => hyD (hnew op hop y hy hy'),
      fun z => (h.ledger hsh).1.stale (by rw [e]; rfl) hyD z⟩

/-- A node of a chain of owning edges off the deletion list with no owning
edge to it from off the list is the chain's first. -/
theorem GState.ChainTo.head_of_alone {g : GState} {chain : List Nat} {t w : Nat}
    (hc : g.ChainTo chain t) (hw : w ∈ chain) (hno : ∀ y, y ∉ g.D → ¬ g.OwnsEdge y w) :
    chain.head? = some w := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
  cases k with
  | zero => rw [List.head?_eq_getElem?]; exact hk
  | succ j =>
    have hj : j < chain.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1; omega
    have hy : chain[j]? = some chain[j] := List.getElem?_eq_getElem hj
    exact absurd (hc.2.2.1 j _ w hy hk) (hno _ (hc.2.1 _ (List.getElem_mem hj)))

/-- **An object no operation in flight parks and owned from off the deletion list
by no edge is kept by no operation in flight** (`PendingOp.keptAt`): a
lender's chain begins at a parked reference (`Lender.parkedAt`) or a
persistent object and goes on by owning edges off the list
(`GState.ChainTo`); a copy's source is parked by its writer
(`EdgeWriter.parked`); a get window's ref has a lender of its own
(`Lender.WinOK`): a parked reference to it, a chain ending in an owning
edge to it, or a persistent count; a get lent by the call's loan
(`Lender.call`) is in flight only at an open window, its loan's head funded
by a reference the call or its caller holds (`DisciplineS.callLoan`), so at
a closed window, or at an object the call and its caller hold no reference
to (`hmh`), it keeps no such object. -/
theorem DisciplineS.notKept_of_alone {W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) {w : Nat} {ow : Obj} (hwo : s.g.V.heap w = some ow)
    (hrc : ow.1.rc ≠ 0) (hph : s.g.pendHeld w = 0)
    (hmh : s.callWin = none ∨ s.mine w + hf w = 0)
    (hno : ∀ y, y ∉ s.g.D → ¬ s.g.OwnsEdge y w) (g' : GState) :
    ∀ op ∈ s.g.pend, w ∉ op.keptAt g' := by
  -- a get lent by the call's loan: the window is open, and its loan's head
  -- is funded by the call or its caller (`DisciplineS.callLoan`)
  have hcall : ∀ {x v : Nat} {b : WinPhase} {chain : List Nat},
      .refGet x v b (.call chain) ∈ s.g.pend →
        s.mine w + hf w = 0 ∧ 0 < s.mine (chain.head?.getD x) + hf (chain.head?.getD x) :=
    fun {x v b chain} hop => by
      obtain ⟨hwx, hloan⟩ := hd.callLoan x v b chain hop
      rcases hmh with hn | hm
      · rw [hn] at hwx; cases hwx
      · exact ⟨hm, hloan⟩
  have hpark : ∀ {op : PendingOp}, op ∈ s.g.pend → 0 < op.parked w → False := fun hop hp => by
    have := PendingOp.parked_le_pendHeld hop w; omega
  -- a lender's chain node
  have hnodes : ∀ {op : PendingOp} {l : Lender} {t : Nat}, op ∈ s.g.pend →
      (∀ q, l.parkedAt q ≤ op.parked q) → l.OK s.g t → w ∈ l.nodes → False :=
    fun {op l t} hop hle hok hw => by
      cases l with
      | parked q => simp [Lender.nodes] at hw
      | slot chain =>
        have hh := GState.ChainTo.head_of_alone hok hw hno
        cases chain with
        | nil => simp [Lender.nodes] at hw
        | cons r rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          have := hle r
          simp only [Lender.parkedAt, ite_true] at this
          exact hpark hop (by omega)
      | persistent chain =>
        obtain ⟨hch, r, o, hr, ho, h0⟩ := hok
        have hh := GState.ChainTo.head_of_alone hch hw hno
        rw [hr] at hh; cases hh
        rw [hwo] at ho; cases ho; exact hrc h0
      | call chain => exact (hok : False).elim
  -- a get window's ref
  have href : ∀ {op : PendingOp} {l : Lender}, op ∈ s.g.pend →
      (∀ q, l.parkedAt q ≤ op.parked q) →
      (∀ chain, l = .call chain →
        s.mine w + hf w = 0 ∧ 0 < s.mine (chain.head?.getD w) + hf (chain.head?.getD w)) →
      l.WinOK s.g w → False := fun {op l} hop hle hcl hok => by
    rcases hok with hok | ⟨-, o, ho, h0⟩ | ⟨chain, rfl, hc⟩
    · cases l with
      | parked q =>
        have e : q = w := hok
        subst e
        have := hle q
        simp only [Lender.parkedAt, ite_true] at this
        exact hpark hop (by omega)
      | slot chain =>
        obtain ⟨-, hnd, -, src, hlast, hown⟩ := hok
        exact hno src (hnd src (List.mem_of_getLast? hlast)) hown
      | persistent chain =>
        obtain ⟨⟨-, hnd, -, src, hlast, hown⟩, -⟩ := hok
        exact hno src (hnd src (List.mem_of_getLast? hlast)) hown
      | call chain => exact (hok : False).elim
    · rw [hwo] at ho; cases ho; exact hrc h0
    · rcases hc with rfl | ⟨-, hnd, -, src, hlast, hown⟩
      · obtain ⟨hm, hp⟩ := hcl [] rfl
        simp only [List.head?_nil, Option.getD_none] at hp
        omega
      · exact hno src (hnd src (List.mem_of_getLast? hlast)) hown
  intro op hop hk
  have hok := hd.pendWF.lender op hop
  cases op with
  | acquire a n l =>
    exact hnodes hop (fun q => Nat.le_refl _) hok.2.1 hk
  | writer wr =>
    simp only [PendingOp.keptAt, PendingOp.nodes, EdgeWriter.nodes] at hk
    split at hk
    · next src e =>
      rw [List.mem_singleton] at hk; subst hk
      exact hpark hop (by simp [PendingOp.parked, EdgeWriter.parked, e])
    · simp at hk
  | refGet x v b l =>
    have hle : ∀ q, l.parkedAt q ≤ (PendingOp.refGet x v b l).parked q := fun q => by
      simp only [PendingOp.parked]; omega
    have hcl : ∀ chain, l = .call chain →
        s.mine w + hf w = 0 ∧ 0 < s.mine (chain.head?.getD x) + hf (chain.head?.getD x) :=
      fun chain e => by subst e; exact hcall hop
    have hnodes' : w ∈ l.nodes → False := fun hw => by
      rcases hok.2.2.2.2.2.1 with hl | ⟨rfl, -⟩ | ⟨chain, rfl, hc⟩
      · exact hnodes hop hle hl hw
      · simp [Lender.nodes] at hw
      · rcases hc with rfl | hc
        · simp [Lender.nodes] at hw
        · have hh := GState.ChainTo.head_of_alone hc hw hno
          obtain ⟨hm, hp⟩ := hcl chain rfl
          rw [hh] at hp
          simp only [Option.getD_some] at hp
          omega
    simp only [PendingOp.keptAt] at hk
    split at hk
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact href hop hle hcl hok.2.2.2.2.2.1
      · exact hnodes' hk
    · exact hnodes' hk
  | release t a => simp [PendingOp.keptAt, PendingOp.nodes] at hk
  | staleCheck t a => simp [PendingOp.keptAt, PendingOp.nodes] at hk

/-- **The child a final drop takes is owned by nothing else**: under the
discipline, a child of the active object at its slot at a count of one
reference has no thread's reference (`DisciplineS.final_unref`) and no
owning edge from off the deletion list: the slot's edge is its one
reference (the count equation, `GlobalCount.margin_sources`). -/
theorem DisciplineS.final_alone {W : List Nat}
    {s : RunState} (hd : DisciplineS Q P hf W s) {i a k w : Nat} {r : DelRun} {o ow : Obj}
    (hr : s.g.dels[i]? = some r) (ha : r.active = some (a, k)) (ho : s.g.V.heap a = some o)
    (hw : (delRefs o.2)[k]? = some w) (hwo : s.g.V.heap w = some ow)
    (h1 : rawCount ow.1.rc = some 1) :
    s.g.held w = 0 ∧ ∀ y, y ∉ s.g.D → ¬ s.g.OwnsEdge y w := by
  have hG := hd.inv.1
  have hsh := hd.deletions
  have hpe : ∀ r b, 0 < s.g.L.count (.edgeInc r b) → ∃ o, s.g.V.heap r = some o ∧
      s.g.L.count (.stale r b) + s.g.L.count (.edgeInc r b) ≤ o.2.refs.count b :=
    fun r b hp => (hd.pendingEdge.edge_le r b hp).2.2.2
  have haD : a ∈ s.g.D := hsh.active_mem hr ha
  have hlt := hsh.owning hr ha ho hw
  have hwD : w ∉ s.g.D := (hG.owning_live ho hlt).2
  have hea : s.g.L.count (.edgeInc a w) = 0 := by
    rcases Nat.eq_zero_or_pos (s.g.L.count (.edgeInc a w)) with h | h
    · exact h
    · exact absurd haD (hd.pendingEdge.edge_le a w h).1
  have hoa : s.g.OwnsEdge a w := by
    unfold GState.OwnsEdge; exact ⟨o, ho, by omega⟩
  -- the count equation at `w`, by entry kind
  obtain ⟨S, hS, -⟩ := id hG
  have hc := hG.count_eq hS hwo hwD h1
  rw [ledgerAt_eq_counts] at hc
  unfold acquiring at hc
  -- one edge beyond the ledger's for each owning source
  have hm : ∀ Y : List Nat, Y.Nodup → (∀ y ∈ Y, s.g.OwnsEdge y w) →
      staleTo s.g.L w + edgeIncTo s.g.L w + Y.length ≤ edgesFrom s.g.V.heap S w :=
    fun Y hY hYo => hG.margin_sources hS hpe hY hYo
  have hm1 : staleTo s.g.L w + edgeIncTo s.g.L w + 1 ≤ edgesFrom s.g.V.heap S w :=
    hm [a] (by simp) (fun y hy => by
    rw [List.mem_singleton] at hy; subst hy; exact hoa)
  -- nothing about `w` undercounts at `-1`
  have hU : ¬ Undercounts s.g.L w := fun hU => by
    have hb := hd.ledgerWF.bound w ow hwo hU
    have h0 : Layout.rcStickyDrop < -1 := by decide
    have hrc : ow.1.rc = 1 ∨ (ow.1.rc < 0 ∧ Layout.rcStuckSt < ow.1.rc ∧ (-ow.1.rc).toNat = 1) := by
      unfold rawCount at h1
      split at h1
      · next hp => left; simp only [Option.some.injEq] at h1; omega
      · split at h1
        · next hn => right; simp only [Option.some.injEq] at h1; exact ⟨hn.1, hn.2, h1⟩
        · cases h1
    omega
  have hsk : s.g.L.count (.skippedInc w) = 0 := List.count_eq_zero.mpr fun hx => hU (.inl hx)
  have hrd : resetDown s.g.L w = 0 := resetDown_eq_zero fun d hx =>
    Classical.byContradiction fun hneg => hU (.inr ⟨d, by omega, hx⟩)
  have hcm := hd.committed w
  -- a second owning source contradicts the count
  have hsec : ∀ y, y ∉ s.g.D → s.g.OwnsEdge y w → False := fun y hyD hy => by
    have hya : y ≠ a := fun e => hyD (e ▸ haD)
    have := hm [a, y] (by simp [Ne.symm hya]) (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hoa
      · exact hy)
    simp only [List.length_cons, List.length_nil] at this
    omega
  exact ⟨(hd.final_unref hr ha ho hw hwo h1).1, hsec⟩

/-- **An object whose one reference is parked is owned by no edge**: at a
count of one reference (`rawCount`), off the deletion list, a reference
an operation in flight parks is the count's one (the count equation, `GlobalCount.count_eq`,
with one edge beyond the ledger's for each owning source,
`GlobalCount.margin_sources`). -/
theorem DisciplineS.held_alone {W : List Nat} {s : RunState} (hd : DisciplineS Q P hf W s)
    {w : Nat} {ow : Obj} (hwo : s.g.V.heap w = some ow) (hwD : w ∉ s.g.D)
    (h1 : rawCount ow.1.rc = some 1) (hh : 1 ≤ s.g.pendHeld w) :
    ∀ y, ¬ s.g.OwnsEdge y w := by
  have hG := hd.inv.1
  have hpe : ∀ r b, 0 < s.g.L.count (.edgeInc r b) → ∃ o, s.g.V.heap r = some o ∧
      s.g.L.count (.stale r b) + s.g.L.count (.edgeInc r b) ≤ o.2.refs.count b :=
    fun r b hp => (hd.pendingEdge.edge_le r b hp).2.2.2
  obtain ⟨S, hS, -⟩ := id hG
  have hc := hG.count_eq hS hwo hwD h1
  rw [ledgerAt_eq_counts] at hc
  unfold acquiring at hc
  have hU : ¬ Undercounts s.g.L w := fun hU => by
    have hb := hd.ledgerWF.bound w ow hwo hU
    have h0 : Layout.rcStickyDrop < -1 := by decide
    have hrc : ow.1.rc = 1 ∨ (ow.1.rc < 0 ∧ Layout.rcStuckSt < ow.1.rc ∧ (-ow.1.rc).toNat = 1) := by
      unfold rawCount at h1
      split at h1
      · next hp => left; simp only [Option.some.injEq] at h1; omega
      · split at h1
        · next hn => right; simp only [Option.some.injEq] at h1; exact ⟨hn.1, hn.2, h1⟩
        · cases h1
    omega
  have hsk : s.g.L.count (.skippedInc w) = 0 := List.count_eq_zero.mpr fun hx => hU (.inl hx)
  have hrd : resetDown s.g.L w = 0 := resetDown_eq_zero fun d hx =>
    Classical.byContradiction fun hneg => hU (.inr ⟨d, by omega, hx⟩)
  have hcm := hd.committed w
  intro y hy
  have := hG.margin_sources hS hpe (Y := [y]) (by simp) (fun z hz => by
    rw [List.mem_singleton] at hz; subst hz; exact hy)
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- A drop that frees its object is at a count of one reference. -/
theorem rawCount_of_decRef_none {rc : Int} (h : decRef rc = none) :
    rawCount rc = some 1 ∧ rc ≠ 0 := by
  have hs : Layout.rcStuckSt < -1 := by decide
  rcases decRef_eq_none h with rfl | rfl
  · exact ⟨by simp [rawCount], by decide⟩
  · refine ⟨?_, by decide⟩
    unfold rawCount
    simp only [show ¬ (0 : Int) < -1 by decide, ite_false, show (-1 : Int) < 0 by decide, hs,
      and_self, ite_true]
    rfl

/-- **A deletion step but a start keeps the operations' lenders** under
the discipline: the one object a step but a start takes onto the deletion
list is a child a final drop takes (`DelStep.scanFinal`), which no
operation in flight keeps (`DisciplineS.final_alone`,
`DisciplineS.notKept_of_alone`). -/
theorem DelStep.pendKept_disc {W : List Nat} {c : Nat → Nat} {s s' : RunState}
    (h : DelStep A c s.g s'.g) (hc : c = fun _ => 0) (hd : DisciplineS Q P hf W s) :
    s.g.PendKept s'.g := by
  refine h.pendKept_of hd.deletions hd.pendWF.lender fun op hop y hy hyD => ?_
  cases h with
  | @start _ _ a =>
    exact absurd (congrFun hc a) (by simp [single])
  | scanFinal hr ha ho hw _ hwo _ hdec hheld _ _ _ _ _ _ _ _ _ hD =>
    rw [hD] at hyD
    rcases List.mem_cons.mp hyD with rfl | hyD
    · obtain ⟨h1, hrc⟩ := rawCount_of_decRef_none hdec
      have hph : s.g.pendHeld y = 0 := by have := hd.committed y; omega
      have hal := hd.final_alone hr ha ho hw hwo h1
      have hmh : s.mine y + hf y = 0 := by have := hd.committed y; have := hal.1; omega
      exact absurd hy (hd.notKept_of_alone hwo hrc hph (.inr hmh) hal.2 _ op hop)
    · exact hyD
  | free _ _ _ _ _ _ _ _ hD => rw [hD] at hyD; exact List.mem_of_mem_erase hyD
  | _ => have e : s'.g.D = s.g.D := by assumption
         rw [e] at hyD; exact hyD

/-- **The frame of an own deletion edge, as `DelStep.disc` asks it**: the
call's references and tokens, the raw and reserved blocks, the markings,
the operations in flight. Every use of `DelOwnFrame`'s fields is here. -/
theorem DelOwnFrame.parts {s s₁ : RunState} (h : DelOwnFrame s s₁) :
    s₁.mine = s.mine ∧ s₁.mineTok = s.mineTok ∧ s₁.hfTok = s.hfTok ∧ s₁.g.raw = s.g.raw ∧
      s₁.g.resv = s.g.resv ∧ s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D) ∧
      s₁.g.pend = s.g.pend :=
  ⟨h.mine, h.mineTok, h.hfTok, h.raw, h.resv, h.marks, h.pend⟩

/-- **A deletion step but a start, in the call's frame, is another
thread's step** (`DelStep.otherStepP_call`, `DelStep.pendKept_disc`). -/
theorem DelStep.otherStepP_frame {W : List Nat} {c : Nat → Nat} {X : Nat → Prop} {s s₁ : RunState}
    (h : DelStep A c s.g s₁.g) (hc : c = fun _ => 0) (hfr : DelOwnFrame s s₁)
    (hd : DisciplineS Q P hf W s) (hlay : s.g.V.LaidOff A X s.g.rd) (htk : s.g.TokensOK) :
    OtherStepP A [] Q P hf c (fun _ => 0) s s₁ := by
  have hpk := h.pendKept_disc hc hd
  subst hc
  obtain ⟨hm, hmt, hht, hraw, hresv, hmk, hpd⟩ := hfr.parts
  exact h.otherStepP_call hd hlay htk (fun q => by have := hd.committed q; omega) hm hmt hht hraw
    hresv hmk hpd hpk

/-- **What another thread's step keeps at a cut**: the discipline
(`DisciplineS.otherStepP`), the call's exempt arrays and the layout but
for them (`OtherStepP.excl_keep`, `OtherStepP.laidE`), and the tokens
(`EnvStepP.tokens`). -/
theorem OtherStepP.cut {W E : List Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A [] Q P hf c p s s') (hd : DisciplineS Q P hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    (hcw : s'.callWin = s.callWin)
    (hrec : ∀ y, s.callWin = some y → s'.g.winCount y = s.g.winCount y ∧
      ∀ w b l, .refGet y w b l ∈ s'.g.pend → .refGet y w b l ∈ s.g.pend)
    (hx : ∀ d ∈ E, CallExcl s d) (hV : s.LaidE A hf E) (ht : s.g.TokensOK) :
    DisciplineS Q P hf W s' ∧ (∀ d ∈ E, CallExcl s' d) ∧ s'.LaidE A hf E ∧ s'.g.TokensOK :=
  ⟨(hd.otherStepPW h hkeep hcw hrec).2.1, fun d hdE => h.excl_keep hd hkeep (hx d hdE),
    h.laidE hd hkeep hx hV, EnvStepP.tokens h.step hV.1 ht⟩

/-- **The call's loop step keeps the cut's facts** (`OtherStepP.cut`). -/
theorem OwnDelLoop.cut {W E : List Nat} {tid i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) (hd : DisciplineS Q P hf W s)
    (hx : ∀ d ∈ E, CallExcl s d) (hV : s.LaidE A hf E) (htk : s.g.TokensOK) :
    DisciplineS Q P hf W s₁ ∧ (∀ d ∈ E, CallExcl s₁ d) ∧ s₁.LaidE A hf E ∧ s₁.g.TokensOK := by
  obtain ⟨-, -, -, hs, hfr⟩ := h
  exact (hs.toDelStep.otherStepP_frame rfl hfr hd hV.1 htk).cut hd
    (fun w _ => by rw [hfr.pend]) hfr.callWin (fun _ hy => nomatch hfr.noWin.symm.trans hy) hx hV htk

/-- **The call's deletion's exit keeps the cut's facts** (`OtherStepP.cut`). -/
theorem OwnDelFinish.cut {W E : List Nat} {tid i : Nat} {s s₁ : RunState}
    (h : OwnDelFinish A tid i s s₁) (hd : DisciplineS Q P hf W s)
    (hx : ∀ d ∈ E, CallExcl s d) (hV : s.LaidE A hf E) (htk : s.g.TokensOK) :
    DisciplineS Q P hf W s₁ ∧ (∀ d ∈ E, CallExcl s₁ d) ∧ s₁.LaidE A hf E ∧ s₁.g.TokensOK := by
  obtain ⟨hs, hfr⟩ := h
  exact (hs.toDelStep.otherStepP_frame rfl hfr hd hV.1 htk).cut hd
    (fun w _ => by rw [hfr.pend]) hfr.callWin (fun _ hy => nomatch hfr.noWin.symm.trans hy) hx hV htk

/-! ## The split start's release transfer -/

/-- The state with a release record closed and its reference left with
the threads: `PendStep.relAbort`'s endpoint. -/
def RunState.dropRel (s : RunState) (t a : Nat) : RunState :=
  ⟨{ s.g with pend := s.g.pend.erase (.release t a) }, s.mine, s.mineTok, s.hfTok, s.callWin⟩

/-- **Closing a release record with nothing else changed is another
thread's step** (`PendStep.relAbort`), at a count its landing does not
add to. -/
theorem RunState.dropRel_otherStepP {Pw : Nat → Prop} {W : List Nat} {s : RunState} {t a : Nat}
    (hd : DisciplineS Q Pw hf W s) (hrec : .release t a ∈ s.g.pend)
    (hno : ∀ o, s.g.V.heap a = some o → ¬ (Layout.rcStuckSt < o.1.rc ∧ o.1.rc < -1)) :
    OtherStepP A [] Q Pw hf (fun _ => 0) (fun _ => 0) s (s.dropRel t a) := by
  have hph := GState.pendHeld_erase_release hrec
  have hP : PendStep A (fun _ => 0) (fun _ => 0) s.g (s.dropRel t a).g :=
    .relAbort hrec hno rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hnc : ∀ x, ¬ s.g.Changed (s.dropRel t a).g x := fun x hx => by
    rcases hx with hx | ⟨o, -, hx⟩
    · exact hx rfl
    · exact hx fun _ _ _ => rfl
  exact {
    step := .pending hP fun x w b l hne => absurd (by
      show (s.g.pend.erase (.release t a)).count _ = _
      rw [List.count_erase]; simp) hne
    notCall := fun q => by have := hd.markHeld_le q; exact Nat.zero_add _ ▸ this
    notPending := fun q => by
      have h1 := hd.committed q
      have h2 : (s.dropRel t a).g.pendHeld q + single a q = s.g.pendHeld q := hph q
      have h3 : (s.dropRel t a).g.markHeld q = s.g.markHeld q := rfl
      have h4 : (s.dropRel t a).g.L = s.g.L := rfl
      rw [h3, h4]
      omega
    mine_eq := rfl
    access := fun x hx => by
      rcases hx with hx | hx
      · exact absurd hx (hnc x)
      · exact absurd hx (Nat.lt_irrefl 0)
    stores := fun x o' y hx hlt => by
      change s.g.V.heap x = some o' at hx
      rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    notHeld := fun x _ _ _ hx => absurd hx (hnc x)
    visibleGain := fun x o o' y hx hx' hlt => by
      change s.g.V.heap x = some o' at hx'
      rw [hx] at hx'; cases hx'; exact absurd hlt (Nat.lt_irrefl _)
    mineTok_eq := rfl
    hfTok_eq := rfl
    tokens := fun _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩
    staleRule := fun _ _ _ _ hne => absurd rfl hne
    reserved := fun x _ hx => by
      rcases hx with hx | ⟨z, hz⟩ | ⟨h1, h2⟩
      · exact absurd hx (hnc x)
      · exact absurd rfl hz
      · exact absurd h1 h2
    newReserved := fun _ h1 h2 => absurd h1 h2
    writerFrame := fun w hw _ => by
      let h := hd.pendingEdge.wf w hw
      exact ⟨rfl, h.notD, h.notReserved, fun _ => rfl⟩
    callMarks := rfl
    pend_eq := .inr (.inl hP)
    pendFrame := fun op hop y hy o ho =>
      ⟨⟨o, ho, rfl, id, fun _ h => h⟩, (hd.pendWF.lender op hop).keptAt_notD hy, fun _ => rfl⟩
    noCallLoan := fun op hl => by
      show (s.g.pend.erase (.release t a)).count op = s.g.pend.count op
      exact List.count_erase_of_ne fun e => by subst e; simp [PendingOp.callLent] at hl }

/-- **Closing the call's release record keeps the discipline**
(`RunState.dropRel_otherStepP`, `DisciplineS.otherStepP`). -/
theorem DisciplineS.dropRel {W : List Nat} {s : RunState} {t a : Nat}
    (hd : DisciplineS Q P hf W s) (hrec : .release t a ∈ s.g.pend)
    (hno : ∀ o, s.g.V.heap a = some o → ¬ (Layout.rcStuckSt < o.1.rc ∧ o.1.rc < -1)) :
    DisciplineS Q P hf W (s.dropRel t a) :=
  (hd.otherStepP (RunState.dropRel_otherStepP (A := .flat) hd hrec hno) (fun w _ => by
    show (s.g.pend.erase (.release t a)).count _ = _
    rw [List.count_erase]; simp) rfl fun _ _ op hop => by
    show (s.g.pend.erase (.release t a)).count op = s.g.pend.count op
    exact List.count_erase_of_ne fun e => hop (by subst e; rfl)).2.1

/-- **The split start's parts**: its consumption and production, the
record, the root at `-1`, the call marking nothing, the labelled start,
and the frame. Every use of `OwnDelStart`'s fields is here. -/
theorem OwnDelStart.parts {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) :
    c = single a ∧ p = (fun _ => 0) ∧ .release tid a ∈ s.g.pend ∧
      (∃ o, s.g.V.heap a = some o ∧ o.1.rc = -1) ∧ s.g.CallIdle ∧
      DelStepAt A (.start tid a) (single a) s.g s₁.g ∧
      s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D) ∧ s₁.g.raw = s.g.raw ∧
      s₁.g.resv = s.g.resv ∧ s₁.g.pend = s.g.pend.erase (.release tid a) ∧
      s₁.mine = s.mine ∧ s₁.mineTok = s.mineTok ∧ s₁.hfTok = s.hfTok := by
  cases h with
  | start rec obj rc idle step marks raw resv pend mine mineTok hfTok =>
    exact ⟨rfl, rfl, rec, ⟨_, obj, rc⟩, idle, step, marks, raw, resv, pend, mine, mineTok, hfTok⟩

/-- **The split start, after its release record is closed, is another
thread's step**: with the record closed and its reference left with the
threads (`RunState.dropRel`, under the discipline `DisciplineS.dropRel`),
the start is another thread's deletion step consuming it
(`DelStep.otherStepP_call`). It keeps the operations' lenders: the root's one
reference was the record's (`DelStepAt.start`'s `held a = 1`), so no
operation in flight but the record parks it and no edge owns it
(`DisciplineS.held_alone`), so none keeps it (`DisciplineS.notKept_of_alone`). -/
theorem OwnDelStart.otherStepP {W : List Nat} {tid a : Nat} {c p : Nat → Nat} {X : Nat → Prop}
    {s s₁ : RunState} (h : OwnDelStart A tid a c p s s₁) (hd : DisciplineS Q P hf W s)
    (hlay : s.g.V.LaidOff A X s.g.rd) (htk : s.g.TokensOK) :
    OtherStepP A [] Q P hf (single a) (fun _ => 0) (s.dropRel tid a) s₁ := by
  obtain ⟨-, -, hrec, ⟨o, ho, hrc⟩, -, hs, hmk, hraw, hresv, hpd, hm, hmt, hht⟩ := h.parts
  have hno : ∀ o, s.g.V.heap a = some o → ¬ (Layout.rcStuckSt < o.1.rc ∧ o.1.rc < -1) :=
    fun o' ho' => by rw [ho] at ho'; cases ho'; omega
  have hdm := hd.dropRel hrec hno
  have hph : ∀ q, (s.dropRel tid a).g.pendHeld q + single a q = s.g.pendHeld q :=
    GState.pendHeld_erase_release hrec
  cases hs with
  | start h0 haD h2 h1 hheld h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hD h16 h17 =>
  rw [ho] at h0; cases h0
  have hds' : DelStep A (single a) (s.dropRel tid a).g s₁.g :=
    .start ho haD h2 h1 hheld h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hD h16 h17
  have hpa := hph a
  have hca := hd.committed a
  simp only [single, ite_true] at hpa
  have hpm : (s.dropRel tid a).g.pendHeld a = 0 := by
    change s.mine a + hf a + s.g.markHeld a + s.g.pendHeld a + _ ≤ s.g.held a at hca
    omega
  have hmm : (s.dropRel tid a).mine a + hf a = 0 := by
    change s.mine a + hf a + s.g.markHeld a + s.g.pendHeld a + _ ≤ s.g.held a at hca
    change s.mine a + hf a = 0
    omega
  have hown := hd.held_alone ho haD h1 (by omega)
  refine hds'.otherStepP_call hdm hlay htk (fun q => ?_) hm hmt hht hraw hresv hmk hpd ?_
  · have h3 := hph q; have h4 := hd.committed q
    show single a q + s.mine q + hf q + s.g.markHeld q + (s.dropRel tid a).g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q
    omega
  · refine hds'.pendKept_of hdm.deletions hdm.pendWF.lender fun op hop y hy hyD => ?_
    rw [hD] at hyD
    rcases List.mem_cons.mp hyD with rfl | hyD
    · exact absurd hy (hdm.notKept_of_alone ho (by rw [hrc]; decide) hpm (.inr hmm)
        (fun z _ hz => hown z hz) _ op hop)
    · exact hyD

end OwnDisc

section Struct

variable {Q P : Nat → Prop} {hf : Nat → Nat}


/-- **The split start keeps the cut's facts**: the record's closing
(`RunState.dropRel_otherStepP`) and the start after it
(`OwnDelStart.otherStepP`), each another thread's step
(`OtherStepP.cut`), keeping the writers. -/
theorem OwnDelStart.cut {W E : List Nat} {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) (hd : DisciplineS Q P hf W s)
    (hx : ∀ d ∈ E, CallExcl s d) (hV : s.LaidE A hf E) (htk : s.g.TokensOK) :
    DisciplineS Q P hf W s₁ ∧ (∀ d ∈ E, CallExcl s₁ d) ∧ s₁.LaidE A hf E ∧ s₁.g.TokensOK := by
  obtain ⟨-, -, hrec, ⟨o, ho, hrc⟩, -, -, -, -, -, hpd, -⟩ := h.parts
  have hno : ∀ o, s.g.V.heap a = some o → ¬ (Layout.rcStuckSt < o.1.rc ∧ o.1.rc < -1) :=
    fun o' ho' => by rw [ho] at ho'; cases ho'; omega
  have hk : ∀ w : EdgeWriter, (s.dropRel tid a).g.pend.count (.writer w) =
      s.g.pend.count (.writer w) := fun w => by
    show (s.g.pend.erase (.release tid a)).count _ = _
    rw [List.count_erase]; simp
  obtain ⟨hn, hn'⟩ := h.callWin_none
  obtain ⟨hd₁, hx₁, hV₁, ht₁⟩ := (RunState.dropRel_otherStepP (A := A) hd hrec hno).cut hd
    (fun w _ => hk w) rfl (fun _ hy => nomatch hn.symm.trans hy) hx hV htk
  exact (h.otherStepP hd hV.1 htk).cut hd₁ (fun w _ => by rw [hpd]; rfl) (hn'.trans hn.symm)
    (fun _ hy => nomatch hn.symm.trans hy) hx₁ hV₁ ht₁
/-! ## The deletion's structure across the call's own steps -/

/-- A loop step replaces the run at its index, recording a release only
the deleting thread's, on the active object's next child. -/
theorem DelStepAt.loop_dels {act : DelAct} {c : Nat → Nat} {g g' : GState}
    (h : DelStepAt A act c g g') (hl : act.isLoop = true) :
    ∃ r r', g.dels[act.idx]? = some r ∧ g'.dels = g.dels.set act.idx r' ∧
      ∀ t w, r'.rel = some (t, w) → t = act.tid ∧
        ∃ b k o, r'.active = some (b, k) ∧ g'.V.heap b = some o ∧ (delRefs o.2)[k]? = some w := by
  cases h with
  | start => simp [DelAct.isLoop] at hl
  | finish => simp [DelAct.isLoop] at hl
  | plainLive hr _ _ _ _ _ _ _ _ _ _ _ _ hd _ => exact ⟨_, _, hr, hd, fun _ _ e => by cases e⟩
  | finalST hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ _ =>
    exact ⟨_, _, hr, hd, fun _ _ e => by cases e⟩
  | skip hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ => exact ⟨_, _, hr, hd, fun _ _ e => by cases e⟩
  | check hr ha _ ho hw _ _ _ _ _ _ _ _ _ hV _ _ _ _ hd _ =>
    refine ⟨_, _, hr, hd, fun t w e => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, _, _, _, ha, by rw [hV]; exact ho, hw⟩
  | commit hr _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ => exact ⟨_, _, hr, hd, fun _ _ e => by cases e⟩
  | finalMT hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ _ =>
    exact ⟨_, _, hr, hd, fun _ _ e => by cases e⟩
  | free hr _ _ _ _ _ _ _ _ _ _ _ hd _ => exact ⟨_, _, hr, hd, fun _ _ e => by cases e⟩
  | pop hr _ _ _ _ _ _ _ _ _ hd _ _ => exact ⟨_, _, hr, hd, fun _ _ e => by cases e⟩

/-- Unmarking keeps a marking's release and whether it is the call's. -/
theorem Marking.unmark_rel (D : List Nat) (m : Marking) :
    (m.unmark D).rel = m.rel ∧ (m.unmark D).byCall = m.byCall ∧
      (m.unmark D).releaser? = m.releaser? := ⟨rfl, rfl, rfl⟩

/-- The markings unmarked: the call still marks nothing, and no marking's
cleanup is the call's thread's. -/
theorem GState.unmark_frame {g g₁ : GState} {tid : Nat} (hmk : g₁.marks = g.marks.map (Marking.unmark g₁.D))
    (hidle : g.CallIdle) (hnc : ∀ m ∈ g.marks, m.releaser? ≠ some tid) :
    g₁.CallIdle ∧ ∀ m ∈ g₁.marks, m.releaser? ≠ some tid := by
  unfold GState.CallIdle
  rw [hmk]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩ <;>
  · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    first | exact hidle m₀ hm₀ | exact hnc m₀ hm₀

/-- **A loop step keeps the deletion's structure**, the run's remaining
reach shared supplied (`runShared₁`) and the discipline after it
(`disc₁`): the run stays at its index, the operations in flight and the
markings' releases are as they were, and the one release a loop step
records is the call's own on the active object's next child. -/
theorem OwnDelLoop.shape {W : List Nat} {tid a i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) (hs : DelPhaseShape Q P tid hf W a i s)
    (disc₁ : DisciplineS Q P hf W s₁)
    (runShared₁ : ∀ r, s₁.g.dels[i]? = some r → ∀ x o, RunReach s₁.g r x →
      s₁.g.V.heap x = some o → isUnshared o.1.rc = false) :
    DelPhaseShape Q P tid hf W a i s₁ := by
  obtain ⟨hat, hby, hl, hst, hfr⟩ := h
  obtain ⟨-, -, -, -, -, hmk, hpd⟩ := hfr.parts
  obtain ⟨r, r', hr, hd, hrel⟩ := hst.loop_dels hl
  rw [hat] at hr hd
  have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
  have hi : s₁.g.dels[i]? = some r' := by rw [hd, List.getElem?_set_self hlt]
  obtain ⟨hidle, hnc⟩ := GState.unmark_frame hmk hs.idle hs.noCleanup
  exact {
    cursor := ⟨r', hi, fun t w e => by obtain ⟨h1, h2⟩ := hrel t w e; exact ⟨h1.trans hby, h2⟩⟩
    noRel := fun b => by rw [hpd]; exact hs.noRel b
    noCleanup := hnc
    childAt := fun j r₀ hj hrr => by
      by_cases e : j = i
      · exact e
      · rw [hd, List.getElem?_set_ne (Ne.symm e)] at hj
        exact hs.childAt j r₀ hj hrr
    noCheck := fun b => by rw [hpd]; exact hs.noCheck b
    idx := hs.idx
    idle := hidle
    tidBound := hs.tidBound
    runShared := runShared₁
    discL := fun _ => disc₁ }

/-! ## The opening facts at an open release -/

/-- **The opening facts at an open release on `a`** (not trusted): the
call has one release record in flight, on `a`; no deletion run's open
child release and no failed marking's cleanup is for the call's thread; no increment
check of the call's is in flight; the call marks nothing; the writer
index is empty; the thread is below `threadBound`; and the record's
target is shared. All but the last are what `OpenCert` gives at the cut
(`OpenCert.relOpen`), its stretch witness aside; the last is
`SeqR.open_shared`'s. -/
structure RelOpen (tid a : Nat) (W : List Nat) (s : RunState) : Prop where
  recs : ∀ b, s.g.pend.count (.release tid b) = if b = a then 1 else 0
  noDel : ∀ b, s.g.dels.countP (fun r => decide (r.rel = some (tid, b))) = 0
  noMark : ∀ b, s.g.marks.countP (fun r => decide (r.rel = some (tid, b))) = 0
  noCheck : ∀ b, s.g.pend.count (.staleCheck tid b) = 0
  idle : s.g.CallIdle
  idx : W = []
  bound : tid < threadBound
  /-- the record's target shared: the check opens a record only in the
  split band, and other threads' steps keep it shared -/
  shared : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false
  /-- the call's get window closed (GETWIN-2): the release runs on the
  call's thread outside `lean_st_ref_get` (io.cpp:1531-1547 at the pin
  4b0b4e96), so no get of the call's is in flight at an open release; the
  check opens the record with the window closed and leaves it closed
  (`OwnRel`'s `noWin`, `OwnRel.callWin_none`), and other threads' steps
  keep it (`OtherStepT.callWin`) -/
  noWin : s.callWin = none

/-- The opening facts from the opening certificate, the target's
sharedness supplied (`SeqR.open_shared` gives it from the discipline at
the certificate's entry). -/
theorem OpenCert.relOpen {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} {s : RunState} {a : Nat} {rcT : Int} {t : Bool}
    (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t))
    (hsh : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false) : RelOpen tid a W s where
  recs := h.count_release
  noDel := h.noDel
  noMark := h.noMark
  noCheck := h.noCheck
  idle := h.idle
  idx := h.idx_nil
  bound := by
    obtain ⟨_, _, _, _, -, hr, -⟩ := h.head
    cases hr with
    | check bound => exact bound
  shared := hsh
  noWin := h.callWin_none

/-- The call marks nothing exactly when it has no marking. -/
theorem GState.callIdle_of_callMarks {g g' : GState} (h : g'.marks.filter (·.byCall) = g.marks.filter (·.byCall))
    (hi : g.CallIdle) : g'.CallIdle := fun r hr => by
  cases hb : r.byCall with
  | false => rfl
  | true =>
    have hm : r ∈ g'.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hb⟩
    rw [h] at hm
    have := hi r (List.mem_filter.mp hm).1
    rw [hb] at this; cases this

/-- **The release check opens the facts**: it pushes the call's one
record from a state where the call's thread was no releaser. -/
theorem OwnRel.relOpen {tid : Nat} {hf : Nat → Nat} {W : List Nat} {a : Nat} {rcT : Int}
    {c p : Nat → Nat} {s s₁ : RunState} (h : OwnRel A tid hf W (.check a rcT) c p s s₁)
    (hnc : ∀ b, s.g.pend.count (.staleCheck tid b) = 0) (hW : s.g.callW W s₁.g = []) :
    RelOpen tid a (s.g.callW W s₁.g) s₁ := by
  have hsc := h.staleCheck_count
  have hid := h.idle.2
  have hsh : ∃ o, s₁.g.V.heap a = some o ∧ isUnshared o.1.rc = false := by
    obtain ⟨o, obj, obs, lo, hi⟩ := h.check_range
    rw [h.check_eq]
    exact ⟨o, obj, isUnshared_eq_false_iff.mpr
      ⟨by have : Layout.rcStuckSt < Layout.rcStickyDrop := by decide
          omega, by omega⟩⟩
  have hnw := h.callWin_none.2
  cases h with
  | check bound free _ _ _ _ _ _ _ _ _ _ _ dels _ _ marks pend =>
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, ?_, hW, bound, hsh, hnw⟩
  · rw [pend, List.count_cons, List.count_eq_zero.mpr (ClosedEntry.not_rel free)]
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  · rw [dels, List.countP_eq_zero]
    intro r hr hrel
    apply free
    unfold GState.releasers
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨r, hr, ?_⟩))
    simp only [decide_eq_true_eq] at hrel
    simp [DelRun.releaser?, hrel]
  · rw [marks, List.countP_eq_zero]
    intro r hr hrel
    apply free
    unfold GState.releasers
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨r, hr, ?_⟩)
    simp only [decide_eq_true_eq] at hrel
    simp [Marking.releaser?, hrel]
  · rw [hsc]; exact hnc b
  · exact hid

/-- **Another thread's step keeps the opening facts**: it leaves the
call's releases (`RelFrame`), increment checks (`OtherStepT.callChecks`)
and markings (`OtherStepT.callMarks`) alone, and keeps the record's
target shared under the discipline (`OtherStepT.shared_rel`). -/
theorem RelOpen.env {Ψ : RetPolicy} {Q P : Nat → Prop} {tid a : Nat} {hf c p : Nat → Nat}
    {W : List Nat} {s s₁ : RunState} (hR : RelOpen tid a W s)
    (h : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s₁) (hfr : RelFrame tid s s₁)
    (hd : DisciplineS Q P hf W s) :
    RelOpen tid a (s₁.g.keepW W) s₁ where
  recs b := (hfr b).1.trans (hR.recs b)
  noDel b := (hfr b).2.1.trans (hR.noDel b)
  noMark b := (hfr b).2.2.trans (hR.noMark b)
  noCheck b := (h.callChecks b).trans (hR.noCheck b)
  idle := GState.callIdle_of_callMarks h.callMarks hR.idle
  idx := by rw [hR.idx]; simp [GState.keepW]
  bound := hR.bound
  shared := h.shared_rel hd (List.count_pos_iff.mp (by
    rw [(hfr a).1, hR.recs a]; simp)) hR.shared
  noWin := h.callWin.trans hR.noWin

/-- **The split start opens the deletion's structure** at `del a 0`, the
run's remaining reach shared supplied (`runShared₁`) and the discipline
after it (`disc₁`): the start consumes the call's one release record,
pushes the call's run at the front with no record of its own, and every
other run and marking releases for other threads only. -/
theorem OwnDelStart.shape {W : List Nat} {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) (hR : RelOpen tid a W s)
    (disc₁ : DisciplineS Q P hf W s₁)
    (runShared₁ : ∀ r, s₁.g.dels[0]? = some r → ∀ x o, RunReach s₁.g r x →
      s₁.g.V.heap x = some o → isUnshared o.1.rc = false) :
    DelPhaseShape Q P tid hf W a 0 s₁ := by
  obtain ⟨-, -, -, -, hidle, hs, hmk, -, -, hpd, -, -, -⟩ := h.parts
  have hd : s₁.g.dels = ⟨some (a, 0), [], none⟩ :: s.g.dels := by
    cases hs with
    | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ => exact hd
  have hnm : ∀ m ∈ s.g.marks, m.releaser? ≠ some tid := fun m hm he => by
    obtain ⟨⟨t, b⟩, hrel, rfl⟩ : ∃ x, m.rel = some x ∧ x.1 = tid := by
      simp only [Marking.releaser?, Option.map_eq_some_iff] at he; exact he
    have := hR.noMark b
    rw [List.countP_eq_zero] at this
    exact this m hm (by simp [hrel])
  obtain ⟨hidle₁, hnc⟩ := GState.unmark_frame hmk hidle hnm
  exact {
    cursor := ⟨_, by rw [hd]; rfl, fun _ _ e => by cases e⟩
    noRel := fun b => by
      rw [hpd, List.count_erase, hR.recs b]
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]
    noCleanup := hnc
    childAt := fun j r hj hrr => by
      cases j with
      | zero => rfl
      | succ j =>
        rw [hd] at hj
        simp only [List.getElem?_cons_succ] at hj
        obtain ⟨⟨t, b⟩, hrel, rfl⟩ : ∃ x, r.rel = some x ∧ x.1 = tid := by
          simp only [DelRun.releaser?, Option.map_eq_some_iff] at hrr; exact hrr
        have := hR.noDel b
        rw [List.countP_eq_zero] at this
        exact absurd (by simp [hrel]) (this r (List.mem_of_getElem? hj))
    noCheck := fun b => by
      rw [hpd, List.count_erase, hR.noCheck b]; simp
    idx := hR.idx
    idle := hidle₁
    tidBound := hR.bound
    runShared := runShared₁
    discL := fun _ => disc₁ }

/-! ## The deletion's structure across other threads' steps -/

/-- An element only one index satisfies is counted once at most, and not
at all when the one at that index fails. -/
theorem List.countP_le_of_unique {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i : Nat} {x : α}, l[i]? = some x →
      (∀ j y, l[j]? = some y → p y = true → j = i) → l.countP p ≤ if p x then 1 else 0
  | [], _, _, h, _ => by simp at h
  | y :: t, 0, x, h, hu => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have ht : t.countP p = 0 := List.countP_eq_zero.mpr fun z hz hpz => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
      exact absurd (hu (j + 1) z (by simpa using hj) hpz) (by omega)
    rw [List.countP_cons, ht]; simp
  | y :: t, i + 1, x, h, hu => by
    have hy : p y = false := by
      cases e : p y
      · rfl
      · exact absurd (hu 0 y rfl e) (by omega)
    rw [List.countP_cons, hy]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    exact List.countP_le_of_unique (i := i) (by simpa using h)
      fun j z hz hp => by have := hu (j + 1) z (by simpa using hz) hp; omega

/-- Two indices with an element satisfying `p` at the second count it
once more than the first alone. -/
theorem List.countP_ge_two {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i j : Nat} {x y : α}, l[i]? = some x → l[j]? = some y → j ≠ i →
      p y = true → (if p x then 1 else 0) + 1 ≤ l.countP p
  | [], _, _, _, _, h, _, _, _ => by simp at h
  | z :: t, 0, 0, _, _, _, _, hne, _ => absurd rfl hne
  | z :: t, 0, j + 1, x, y, hx, hy, _, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    have : 0 < t.countP p :=
      List.countP_pos_iff.mpr ⟨y, List.mem_of_getElem? (by simpa using hy), hp⟩
    rw [List.countP_cons]; split <;> omega
  | z :: t, i + 1, 0, x, y, hx, hy, _, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    have : (if p x then 1 else 0) ≤ t.countP p := by
      split
      · exact List.countP_pos_iff.mpr ⟨x, List.mem_of_getElem? (by simpa using hx), by assumption⟩
      · exact Nat.zero_le _
    rw [List.countP_cons, hp]; simp only [ite_true]; omega
  | z :: t, i + 1, j + 1, x, y, hx, hy, hne, hp => by
    have := List.countP_ge_two (l := t) (by simpa using hx) (by simpa using hy)
      (fun e => hne (by rw [e])) hp
    rw [List.countP_cons]; omega

/-- No element releases for the thread exactly when no count of its
releases is positive. -/
theorem List.noRel_iff {α : Type} {rel : α → Option (Nat × Nat)} {l : List α} {tid : Nat} :
    (∀ x ∈ l, (rel x).map (·.1) ≠ some tid) ↔
      ∀ b, l.countP (fun x => decide (rel x = some (tid, b))) = 0 := by
  constructor
  · intro h b
    rw [List.countP_eq_zero]
    intro x hx he
    simp only [decide_eq_true_eq] at he
    exact h x hx (by simp [he])
  · intro h x hx he
    obtain ⟨⟨t, b⟩, hrel, rfl⟩ : ∃ y, rel x = some y ∧ y.1 = tid := by
      simp only [Option.map_eq_some_iff] at he; exact he
    have := h b
    rw [List.countP_eq_zero] at this
    exact this x hx (by simp [hrel])

/-- **Another thread's step keeps the deletion's structure**, the call's
record (`RecordOKAt`), the run's remaining reach shared and the discipline
after it supplied: the edit moves the call's run with its cursor
(`DelsEdit.cursor_run`), the call's releases are as they were
(`RelFrame`): none in flight, none a marking's, and of the runs only
the call's at most, which is still where it was; the call's checks
(`OtherStepT.callChecks`) and markings (`OtherStepT.callMarks`) are left
alone; the writer index stays empty. -/
theorem EnvE_RDAt.shape {Ψ : RetPolicy} {c p : Nat → Nat} {W : List Nat} {tid a i i₁ : Nat}
    {e : DelsEdit} {s s₁ : RunState} (h : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s₁)
    (hfr : RelFrame tid s s₁) (he : e.Apply s.g.dels s₁.g.dels) (hc : e.cursor i = some i₁)
    (hs : DelPhaseShape Q P tid hf W a i s) (hok₁ : RecordOKAt tid i₁ s₁.g)
    (disc₁ : DisciplineS Q P hf (s₁.g.keepW W) s₁)
    (runShared₁ : ∀ r, s₁.g.dels[i₁]? = some r → ∀ x o, RunReach s₁.g r x →
      s₁.g.V.heap x = some o → isUnshared o.1.rc = false) :
    DelPhaseShape Q P tid hf (s₁.g.keepW W) a i₁ s₁ := by
  obtain ⟨r, hr, -⟩ := hs.cursor
  have hr₁ := DelsEdit.cursor_run hr he hc
  have hu : ∀ b, s.g.dels.countP (fun x => decide (x.rel = some (tid, b))) ≤
      if decide (r.rel = some (tid, b)) then 1 else 0 := fun b =>
    List.countP_le_of_unique hr fun j y hj hp => hs.childAt j y hj (by
      simp only [decide_eq_true_eq] at hp; simp [DelRun.releaser?, hp])
  exact {
    cursor := ⟨r, hr₁, fun t w e => by
      obtain ⟨h1, b, k, ob, h2, h3, h4, -⟩ := hok₁ r hr₁ t w e
      exact ⟨h1, b, k, ob, h2, h3, h4⟩⟩
    noRel := fun b => (hfr b).1.trans (hs.noRel b)
    noCleanup := List.noRel_iff (rel := Marking.rel).mpr fun b =>
      (hfr b).2.2.trans (List.noRel_iff (rel := Marking.rel).mp hs.noCleanup b)
    childAt := fun j y hj hy => by
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨⟨t, b⟩, hrel, rfl⟩ : ∃ x, y.rel = some x ∧ x.1 = tid := by
        simp only [DelRun.releaser?, Option.map_eq_some_iff] at hy; exact hy
      have h2 := List.countP_ge_two (p := fun x => decide (x.rel = some (t, b))) hr₁ hj hne
        (by simp [hrel])
      have h3 := (hfr b).2.1
      have h4 := hu b
      dsimp only at h3 h4
      rw [← h3] at h4
      omega
    noCheck := fun b => (h.callChecks b).trans (hs.noCheck b)
    idx := by rw [hs.idx]; simp [GState.keepW]
    idle := GState.callIdle_of_callMarks h.callMarks hs.idle
    tidBound := hs.tidBound
    runShared := runShared₁
    discL := fun _ => disc₁ }

/-! ## The split start's run is public -/

/-- What the call's run has to drop at its start is contained in what
owning edges reach from its root before the start: the root's slots, none
dropped, and the owning edges on from them off the deletion list. -/
theorem OwnDelStart.reach {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) {x : Nat}
    (hx : RunReach s₁.g ⟨some (a, 0), [], none⟩ x) :
    OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x := by
  obtain ⟨-, -, -, -, -, hs, -⟩ := h.parts
  cases hs with
  | start _ _ _ _ _ _ hst _ _ hV _ _ _ _ hL =>
  induction hx with
  | @slot a' k j w o ha ho _ hw =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    rw [hV] at ho
    refine .edge (.root rfl) ho ?_ trivial
    rw [hst w, ← delRefs_count]
    exact List.count_pos_iff.mpr (List.mem_of_getElem? hw)
  | queued ht => cases ht
  | step _ _ hown ih =>
    obtain ⟨o, ho, hlt⟩ := hown
    rw [hV] at ho; rw [hL] at hlt
    exact .edge ih ho (by omega) trivial

/-- **The split start's run is public**: what it has to drop is in what
owning edges reach from the root, which the call's release record
exposes, so no marking has it (`DisciplineS.pendPublic`), and which is
shared (`DisciplineS.reach_shared`, the root at `-1`). -/
theorem OwnDelStart.runPublic {W : List Nat} {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) (hd : DisciplineS Q P hf W s) {x : Nat}
    (hx : RunReach s₁.g ⟨some (a, 0), [], none⟩ x) :
    (∃ o, s₁.g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧ ¬ s₁.g.Marked x ∧
      ¬ s₁.g.Reserved x := by
  have hr := h.reach hx
  obtain ⟨-, -, hrec, ⟨o, ho, hrc⟩, -, hs, hmk, -⟩ := h.parts
  have hpa : 1 ≤ s.g.pendHeld a := by
    have := GState.pendHeld_erase_release hrec a; simp [single] at this; omega
  have hpub : ∀ y, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) y →
      ¬ s.g.Marked y ∧ ¬ s.g.Reserved y :=
    fun y hy => hd.pendPublic y (hy.trans_roots fun r hr => .root (by subst hr; exact .inl hpa))
  have haD : a ∉ s.g.D := (hd.rec_live hrec).2.1
  obtain ⟨⟨o', ho', hsh⟩, -⟩ := hd.reach_shared ⟨o, ho, by rw [hrc]; decide⟩ haD
    (fun y hy => (hpub y hy).1) hr
  have hV : s₁.g.V = s.g.V := by cases hs with | start _ _ _ _ _ _ _ _ _ hV => exact hV
  refine ⟨⟨o', by rw [hV]; exact ho', hsh⟩, fun ⟨m, hm, hxm⟩ => ?_, fun ⟨m, hm, hxm⟩ => ?_⟩
  · rw [hmk] at hm
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    exact (hpub x hr).1 ⟨m₀, hm₀, (List.mem_filter.mp hxm).1⟩
  · rw [hmk] at hm
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    exact (hpub x hr).2 ⟨m₀, hm₀, hxm⟩

/-! ## The call's run across its own loop steps -/

/-- Appending entries no `edgeInc` among them keeps the `edgeInc` counts
and raises none of the `stale` ones down. -/
theorem InFlight.counts_append {L E : List InFlight} (hE : ∀ e ∈ E, ∀ x y, e ≠ .edgeInc x y)
    (x y : Nat) : L.count (.stale x y) ≤ (L ++ E).count (.stale x y) ∧
      (L ++ E).count (.edgeInc x y) = L.count (.edgeInc x y) := by
  refine ⟨by rw [List.count_append]; omega, ?_⟩
  rw [List.count_append, List.count_eq_zero.mpr fun h => hE _ h x y rfl]; rfl

/-- **An owning edge after a deletion step was one before**, its source
off the list before: a step keeps bodies, adds `stale` entries but
removes those only of the object it frees, and changes no `edgeInc`
entry. -/
theorem DelStep.ownsEdge_back {c : Nat → Nat} {g g₁ : GState} (h : DelStep A c g g₁) {x y : Nat}
    (hx : x ∉ g₁.D) (he : g₁.OwnsEdge x y) : x ∉ g.D ∧ g.OwnsEdge x y := by
  obtain ⟨o₁, ho₁, hlt⟩ := he
  have hbody : ∃ o, g.V.heap x = some o ∧ o₁.2 = o.2 := by
    rcases h.heap x with e | ⟨o, rc', h₁, h₂, -⟩ | e
    · exact ⟨o₁, by rw [← e]; exact ho₁, rfl⟩
    · rw [h₂] at ho₁; cases ho₁; exact ⟨o, h₁, rfl⟩
    · rw [e] at ho₁; cases ho₁
  obtain ⟨o, ho, hb⟩ := hbody
  have key : ∀ E : List InFlight, (∀ e ∈ E, ∀ x y, e ≠ .edgeInc x y) → g₁.L = g.L ++ E →
      g.OwnsEdge x y := fun E hE hL => by
    obtain ⟨h1, h2⟩ := InFlight.counts_append hE x y
    rw [← hL] at h1 h2
    exact ⟨o, ho, by rw [← hb]; omega⟩
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hD =>
    rw [hD] at hx
    exact ⟨fun h => hx (List.mem_cons_of_mem _ h), key [] (by simp) (by rw [hL]; simp)⟩
  | scanLive _ _ _ _ _ _ _ _ _ _ hD hL =>
    rw [hD] at hx
    refine ⟨hx, key _ ?_ (by rw [hL, List.append_assoc])⟩
    intro e he' a b
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | rfl
    · split at he' <;> simp_all
    · simp
  | scanFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD hL =>
    rw [hD] at hx
    exact ⟨fun h => hx (List.mem_cons_of_mem _ h), key _ (by simp) hL⟩
  | scanCommit _ _ _ _ _ _ _ _ _ _ _ _ hD hL => rw [hD] at hx; exact ⟨hx, key _ (by simp) hL⟩
  | @free _ _ i a k r oa _ _ _ _ _ _ hfree _ hD hL =>
    have hxa : x ≠ a := by
      rintro rfl
      obtain ⟨o₂, n, -, -, hV, -⟩ := hfree
      rw [hV] at ho₁
      exact absurd ho₁ (by show LeanHeap.erase _ x x ≠ some o₁; simp [LeanHeap.erase_apply])
    rw [hD] at hx
    refine ⟨fun h => hx ((List.mem_erase_of_ne hxa).mpr h), o, ho, ?_⟩
    have hs : g₁.L.count (.stale x y) = g.L.count (.stale x y) := by
      rw [hL, List.count_filter (by simp [InFlight.src, hxa])]
    have hei : g₁.L.count (.edgeInc x y) = g.L.count (.edgeInc x y) := by
      rw [hL, List.count_filter (by simp [InFlight.src])]
    rw [← hs, ← hei, ← hb]; exact hlt
  | _ =>
    have hD : g₁.D = g.D := by assumption
    have hL : g₁.L = g.L := by assumption
    rw [hD] at hx; exact ⟨hx, key [] (by simp) (by rw [hL]; simp)⟩

/-- An object after a deletion step was there before, with its body. -/
theorem DelStep.heap_back {c : Nat → Nat} {g g₁ : GState} (h : DelStep A c g g₁) {x : Nat}
    {o₁ : Obj} (ho₁ : g₁.V.heap x = some o₁) : ∃ o, g.V.heap x = some o ∧ o₁.2 = o.2 := by
  rcases h.heap x with e | ⟨o, rc', h₁, h₂, -⟩ | e
  · exact ⟨o₁, by rw [← e]; exact ho₁, rfl⟩
  · rw [h₂] at ho₁; cases ho₁; exact ⟨o, h₁, rfl⟩
  · rw [e] at ho₁; cases ho₁

/-- What a run has to drop after a step is what it had before, given that
it is so of the roots: the active object's slots from the cursor on and
the queued objects' slots. -/
theorem RunReach.back_step {c : Nat → Nat} {g g₁ : GState} (h : DelStep A c g g₁) {r r₁ : DelRun}
    {x : Nat} (hx : RunReach g₁ r₁ x)
    (hslot : ∀ (a k j w : Nat) (o : Obj), r₁.active = some (a, k) → g₁.V.heap a = some o → k ≤ j →
      (delRefs o.2)[j]? = some w → RunReach g r w)
    (hq : ∀ (t j w : Nat) (o : Obj), t ∈ r₁.todo → g₁.V.heap t = some o → (delRefs o.2)[j]? = some w →
      RunReach g r w) : RunReach g r x := by
  induction hx with
  | slot ha ho hk hw => exact hslot _ _ _ _ _ ha ho hk hw
  | queued ht ho hw => exact hq _ _ _ _ ht ho hw
  | step _ hxD hown ih =>
    obtain ⟨hxD', hown'⟩ := h.ownsEdge_back hxD hown
    exact .step ih hxD' hown'

/-- **What the call's run has to drop after a loop step it had to drop
before**: a drop moves the cursor past a slot, a check keeps the roots, a free leaves the queued objects, a pop makes the head the active
object from its first slot, and a final drop queues a child whose slots
are all owning edges off the list: it has no `stale` entry, and as it is
public no edge writer's `edgeInc` entry (`PendingEdgesWF.edge_le`). The
single-threaded arms do not apply (`DelPhaseShape.noST`). -/
theorem OwnDelLoop.reach_back {W : List Nat} {tid a i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) (hs : DelPhaseShape Q P tid hf W a i s)
    (hd : DisciplineS Q P hf W s) {r r₁ : DelRun} (hr : s.g.dels[i]? = some r)
    (hr₁ : s₁.g.dels[i]? = some r₁)
    (hpub : ∀ x, RunReach s.g r x → (∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧
      ¬ s.g.Marked x ∧ ¬ s.g.Reserved x) {x : Nat}
    (hx : RunReach s₁.g r₁ x) : RunReach s.g r x := by
  obtain ⟨hnp, hnf⟩ := hs.noST h
  obtain ⟨hat, -, hloop, hst, -⟩ := h
  have hds := hst.toDelStep
  have hb := fun {x} {o₁} (ho₁ : s₁.g.V.heap x = some o₁) => hds.heap_back ho₁
  have hset : ∀ {r' : DelRun}, s₁.g.dels = s.g.dels.set i r' → r₁ = r' := fun {r'} e => by
    rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hr).1] at hr₁
    exact (Option.some.inj hr₁).symm
  -- the active object's slots from the cursor on, with the cursor moved by one
  have hadv : ∀ a k, r.active = some (a, k) → ∀ (a' k' j w : Nat) (o : Obj), some (a, k + 1) = some (a', k') →
      s₁.g.V.heap a' = some o → k' ≤ j → (delRefs o.2)[j]? = some w → RunReach s.g r w :=
    fun a k ha a' k' j w o e ho hj hw => by
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨o₀, ho₀, hbo⟩ := hb ho
      rw [hbo] at hw
      exact .slot ha ho₀ (by omega) hw
  have hsame : ∀ (t j w : Nat) (o : Obj), t ∈ r.todo → s₁.g.V.heap t = some o → (delRefs o.2)[j]? = some w →
      RunReach s.g r w := fun t j w o ht ho hw => by
    obtain ⟨o₀, ho₀, hbo⟩ := hb ho
    rw [hbo] at hw
    exact .queued ht ho₀ hw
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hst
  cases hst with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | plainLive => exact absurd rfl (hnp _ _ _ _ _)
  | finalST => exact absurd rfl (hnf _ _ _ _ _)
  | skip hr' ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'; obtain rfl := hset hdl
    exact RunReach.back_step hds hx (hadv _ _ ha) hsame
  | commit hr' ha _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'; obtain rfl := hset hdl
    exact RunReach.back_step hds hx (hadv _ _ ha) hsame
  | check hr' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'; obtain rfl := hset hdl
    refine RunReach.back_step hds hx (fun a k j w o ha ho hj hw => ?_) hsame
    obtain ⟨o₀, ho₀, hbo⟩ := hb ho
    rw [hbo] at hw
    exact .slot ha ho₀ hj hw
  | free hr' _ _ _ _ _ _ _ _ _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'; obtain rfl := hset hdl
    exact RunReach.back_step hds hx (fun _ _ _ _ _ e => by cases e) hsame
  | pop hr' _ _ htodo _ _ _ _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'; obtain rfl := hset hdl
    refine RunReach.back_step hds hx (fun a k j w o ha ho _ hw => ?_)
      (fun t j w o ht ho hw => hsame t j w o (by rw [htodo]; exact List.mem_cons_of_mem _ ht) ho hw)
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact hsame _ j w o (by rw [htodo]; exact List.mem_cons_self ..) ho hw
  | @finalMT _ _ _ _ _ _ _ _ _ ow hr' ha _ ho hw _ hwo _ _ _ _ hstw _ _ _ hV _ _ _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'; obtain rfl := hset hdl
    have hwR : RunReach s.g r _ := .slot ha ho (Nat.le_refl _) hw
    obtain ⟨⟨ow', hwo', hsh⟩, hwm, -⟩ := hpub _ hwR
    rw [hwo] at hwo'; cases hwo'
    have hwD : _ ∉ s.g.D := (hd.inv.1.owning_live ho (hd.deletions.owning hr ha ho hw)).2
    have hvis : Visible hf s _ := .root (.inr ⟨⟨ow, hwo, hsh, .inr hwm⟩, hwD⟩)
    refine RunReach.back_step hds hx (hadv _ _ ha) (fun t j z o ht ho' hz => ?_)
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [hV] at ho'; rw [hwo] at ho'; cases ho'
      have he : s.g.L.count (.edgeInc _ z) = 0 :=
        Nat.eq_zero_of_not_pos fun hp => (hd.pendingEdge.edge_le _ z hp).2.2.1 hvis
      refine .step hwR hwD ⟨ow, hwo, ?_⟩
      rw [hstw z, he, ← delRefs_count]
      exact List.count_pos_iff.mpr (List.mem_of_getElem? hz)
    · exact hsame t j z o ht ho' hz

/-- **The call's loop step keeps its run public** (`OwnDelLoop.reach_back`):
what the run has to drop after it was public before, off the deletion
list, so the step frees none of it (`DelStep.freed`), keeps it shared
(`isUnshared_delMove_eq`), and marks and reserves nothing (`Marking.unmark`
only drops marks). -/
theorem OwnDelLoop.runPublic {W : List Nat} {tid a i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) (hs : DelPhaseShape Q P tid hf W a i s)
    (hd : DisciplineS Q P hf W s) {r r₁ : DelRun} (hr : s.g.dels[i]? = some r)
    (hr₁ : s₁.g.dels[i]? = some r₁)
    (hpub : ∀ x, RunReach s.g r x → (∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧
      ¬ s.g.Marked x ∧ ¬ s.g.Reserved x) {x : Nat} (hx : RunReach s₁.g r₁ x) :
    (∃ o, s₁.g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧ ¬ s₁.g.Marked x ∧
      ¬ s₁.g.Reserved x := by
  have hx₀ := h.reach_back hs hd hr hr₁ hpub hx
  obtain ⟨⟨o, ho, hsh⟩, hm, hres⟩ := hpub x hx₀
  have hxD := (RunReach.live hd.inv hd.deletions (List.mem_of_getElem? hr) hx₀).2
  obtain ⟨-, -, -, hst, hfr⟩ := h
  obtain ⟨-, -, -, -, -, hmk, -⟩ := hfr.parts
  have hds := hst.toDelStep
  refine ⟨?_, fun ⟨m, hm', hxm⟩ => ?_, fun ⟨m, hm', hxm⟩ => ?_⟩
  · rcases hds.heap x with e | ⟨o₁, rc', h₁, h₂, hmv⟩ | e
    · exact ⟨o, by rw [e]; exact ho, hsh⟩
    · rw [ho] at h₁; cases h₁
      exact ⟨_, h₂, (isUnshared_delMove_eq hmv).trans hsh⟩
    · exact absurd (hds.freed hd.deletions ho e) hxD
  · rw [hmk] at hm'
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm'
    exact hm ⟨m₀, hm₀, (List.mem_filter.mp hxm).1⟩
  · rw [hmk] at hm'
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm'
    exact hres ⟨m₀, hm₀, hxm⟩

/-! ## The cut invariant -/

/-- With the writers unchanged, the call starts none: an empty index stays empty. -/
theorem GState.callW_nil_of_writers {g g' : GState} (h : g'.writers = g.writers) :
    g.callW [] g' = [] := by
  unfold GState.callW
  rw [List.filter_eq_nil_iff, h]
  intro d hd
  simp [hd]

/-- **What a base own edge owes the layout with exempt arrays** (not
trusted): `OwnE_R.laidY`'s edge-local premises at the exemptions `E`
before and `E'` after (an exempt object seen after is exempt after; a
fresh object is encoded or exempt; an object a writer's finish newly
shows is encoded or exempt), and the exempt arrays after as
`RunState.LaidE` and `CallExcl` have them. At `E = E' = []` it is the
plain layout's two premises. -/
def OwnLayOb (A : AddrProfile) (hf : Nat → Nat) (E E' : List Nat) (s s₁ : RunState) : Prop :=
  (∀ b, b ∈ E → (s₁.g.V.heap b).isSome → b ∉ s₁.g.D → Visible hf s₁ b → b ∈ E') ∧
  (∀ b o, s.g.V.heap b = none → s₁.g.V.heap b = some o → ObjAt A s₁.g.rd b o ∨ b ∈ E') ∧
  (∀ w, .writer w ∈ s.g.pend → s₁.g.pend = s.g.pend.erase (.writer w) →
    ∀ b o, s₁.g.V.heap b = some o → Visible hf s₁ b → ¬ Visible hf s b → b ≠ w.dst →
      ObjAt A s₁.g.rd b o ∨ b ∈ E') ∧
  (∀ x ∈ E', ∃ h cap rd₀, s₁.g.V.heap x = some (h, .array cap []) ∧
    WritesOnly rd₀ s₁.g.rd (x + Layout.offSize) 8 ∧ ObjAt A rd₀ x (h, .array cap []) ∧
    ZeroPadded rd₀ x (h, .array cap [])) ∧
  (∀ d ∈ E', CallExcl s₁ d)

/-- **The phase's facts at a cut** (not trusted): at `idle`, none; at an
open release on `a`, the opening facts (`RelOpen`: the call's one
release record, on `a`, no deletion run or marking with an open release
for the call (`rel = some (tid, _)`), no increment check of the call's,
no marking of the call's in flight, the writer index empty, the
thread below `threadBound`, all of which `OpenCert.relOpen` derives from
the opening certificate, and the record's target shared, which
`SeqR.open_shared` gives at the certificate's end from the discipline at
its entry); during the
call's deletion of `a` at run `i`, the deletion's invariant
(`DelPhaseInv`), the call's open child record well formed (`RecordOKAt`),
the run's remaining reach public (`RunPublic`), and the bytes its steps
read of the run's nodes (`RunBytes`: the active node's from its cursor,
the queued nodes' and their links; a child's count word is not among
them). -/
def PhaseFacts (Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (W : List Nat) :
    PhaseRD → RunState → Prop
  | .base .idle, _ => True
  | .base (.rel a _ _), s => RelOpen tid a W s
  | .del a i, s => DelPhaseInv Q P tid hf W a i s ∧ RecordOKAt tid i s.g ∧
      ∃ r, s.g.dels[i]? = some r ∧ RunPublic s.g r ∧ RunBytes s.g r

/-- **The cut invariant of the call's sequenced release with its
deletion** (not trusted): the discipline at the writer index, the layout
but for the exempt arrays `E` (`RunState.LaidE`), each held by the call
exclusively (`CallExcl`), the tokens, and the phase's facts
(`PhaseFacts`). At an open release these are the opening facts
(`RelOpen`), not the opening certificate: the call's one release record,
on `a`; no deletion run or marking with an open release for the call
(`rel = some (tid, _)`); no increment check of the call's; no marking of
the call's in flight (`GState.CallIdle`); the writer index
empty; the thread below `threadBound`; and the record's target shared.
The entry lemma (`PhaseCut.of_open`) derives all but the last from the
certificate (`OpenCert.relOpen`) and takes the last as a premise, which
`SeqR.open_shared` supplies when the opening stretch is seeded with the
discipline at the certificate's entry (not the discipline at the cut). -/
def PhaseCut (A : AddrProfile) (Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (E W : List Nat)
    (φ : PhaseRD) (s : RunState) : Prop :=
  DisciplineS Q P hf W s ∧ s.LaidE A hf E ∧ (∀ d ∈ E, CallExcl s d) ∧ s.g.TokensOK ∧
    PhaseFacts Q P tid hf W φ s

/-- The release check's writer index is empty: it starts no writer and the
call has none in flight on the index. -/
theorem OwnRel.check_callW {tid : Nat} {hf : Nat → Nat} {W : List Nat} {a : Nat} {rcT : Int}
    {c p : Nat → Nat} {s s₁ : RunState} (hr : OwnRel A tid hf W (.check a rcT) c p s s₁) :
    s.g.callW W s₁.g = [] := by
  have hnw := hr.check_noWriter
  have hwr := hr.writers_eq
  unfold GState.callW
  rw [List.filter_eq_nil_iff]
  intro d hd
  rw [hwr] at hd
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
  simp only [decide_eq_true_eq, not_or, Decidable.not_not]
  exact ⟨hnw w hw, List.mem_map_of_mem hw⟩

/-- The call's own deletion edges (not trusted): the split start, a loop
step, the exit. -/
def OwnDelEdge (A : AddrProfile) (tid : Nat) (c p : Nat → Nat) (s s₁ : RunState) : Prop :=
  (∃ a, OwnDelStart A tid a c p s s₁) ∨ (∃ i act, OwnDelLoop A tid i act s s₁) ∨
    (∃ i, OwnDelFinish A tid i s s₁)

end Struct

section Cut

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- The deletion's facts at the run after an own deletion edge, from the
structure, the record and the run's reach public. -/
theorem PhaseFacts.del_of {W : List Nat} {a i : Nat} {s : RunState} {r : DelRun}
    (hd : DisciplineS Q P hf W s) (hr : s.g.dels[i]? = some r) (hok : RecordOKAt tid i s.g)
    (hpub : RunPublic s.g r) (hB : RunBytes s.g r)
    (hsh : (∀ r, s.g.dels[i]? = some r → ∀ x o, RunReach s.g r x →
      s.g.V.heap x = some o → isUnshared o.1.rc = false) → DelPhaseShape Q P tid hf W a i s) :
    PhaseFacts Q P tid hf W (.del a i) s :=
  ⟨⟨hsh fun r' hr' x o hx ho => by
      rw [hr] at hr'; cases hr'
      obtain ⟨⟨o', ho', hu⟩, -⟩ := hpub x hx
      rw [ho] at ho'; cases ho'; exact hu, hd.ledgerWF⟩, hok, r, hr, hpub, hB⟩

/-- **The call's own edge keeps the cut invariant**: a base edge
(`SeqR.own_disc`, `OwnE_R.laidY` with the edge's layout obligations
`OwnLayOb`, `OwnE_R.tokens`; the check opens the facts, `OwnRel.relOpen`);
the split start (`OwnDelStart.cut`, `OwnDelStart.shape`,
`OwnDelStart.recordOKAt`, `OwnDelStart.runPublic`); a loop step
(`OwnDelLoop.cut`, `OwnDelLoop.shape`, `OwnDelLoop.recordOKAt`,
`OwnDelLoop.runPublic`); the exit (`OwnDelFinish.cut`). A deletion
edge keeps the exempt arrays (`hdel`). -/
theorem PhaseCut.own {E E' W : List Nat} {φ φ₁ : PhaseRD} {c p : Nat → Nat} {s s₁ : RunState}
    (step : OwnE_RD A Ψ Q₀ Q tid hf W φ c p s s₁ φ₁)
    (seqCheck : ∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
      s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a))
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hbase : ∀ ψ ψ₁, OwnE_R A Ψ Q₀ Q tid hf W ψ c p s s₁ ψ₁ → OwnLayOb A hf E E' s s₁)
    (hdel : OwnDelEdge A tid c p s s₁ → E' = E)
    (hcut : PhaseCut A Q P tid hf E W φ s) :
    PhaseCut A Q P tid hf E' (s.g.callW W s₁.g) φ₁ s₁ := by
  obtain ⟨hd, hV, hx, ht, hF⟩ := hcut
  rcases step with ⟨ψ, ψ₁, rfl, rfl, hs⟩ | ⟨a, rcT, t, rfl, rfl, hs⟩ |
      ⟨a, i, act, rfl, rfl, rfl, rfl, hl⟩ | ⟨a, i, rfl, rfl, rfl, rfl, hfn⟩
  · -- a base edge
    obtain ⟨hY, hnew, hfin, hex, hx'⟩ := hbase ψ ψ₁ hs
    refine ⟨SeqR.own_disc hs hd hQ₀ hM, ⟨OwnE_R.laidY hs hd hQ₀ hM hV.1 hY hnew hfin, hex⟩, hx',
      OwnE_R.tokens hs hd hV.1 ht, ?_⟩
    rcases hs with ⟨-, rfl, -⟩ | ⟨b, rcT, t, -, rfl, hr⟩ | ⟨b, rcT, t, -, rfl, -⟩
    · trivial
    · refine OwnRel.relOpen hr (fun b' => Nat.eq_zero_of_not_pos fun hpos => ?_) hr.check_callW
      have := seqCheck b' hpos
      rw [hr.staleCheck_count] at this
      exact Nat.lt_irrefl _ this
    · trivial
  · -- the split start
    have hR : RelOpen tid a W s := hF
    obtain rfl : E' = E := hdel (.inl ⟨a, hs⟩)
    obtain ⟨hd₁, hx₁, hV₁, ht₁⟩ := hs.cut hd hx hV ht
    obtain ⟨-, -, -, -, -, hst, -, -, -, hpd, -⟩ := hs.parts
    have hw : s₁.g.writers = s.g.writers := by
      unfold GState.writers; rw [hpd]; exact GState.writers_erase_release s.g tid a
    have hW := hR.idx
    subst hW
    rw [GState.callW_nil_of_writers hw]
    have hr' : s₁.g.dels[0]? = some ⟨some (a, 0), [], none⟩ := by
      generalize single a = c₀ at hst
      cases hst with
      | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl _ => rw [hdl]; rfl
    exact ⟨hd₁, hV₁, hx₁, ht₁, PhaseFacts.del_of hd₁ hr' hs.recordOKAt.2
      (fun x hx => hs.runPublic hd hx) (hs.runBytes hd hV hx) fun hrs => hs.shape hR hd₁ hrs⟩
  · -- a loop step
    obtain ⟨hinv, -, r, hr, hpub, hB⟩ := hF
    have hsh := hinv.1
    obtain rfl : E' = E := hdel (.inr (.inl ⟨i, act, hl⟩))
    have hW := hsh.idx
    subst hW
    obtain ⟨hd₁, hx₁, hV₁, ht₁⟩ := hl.cut hd hx hV ht
    have hw : s₁.g.writers = s.g.writers := by
      obtain ⟨-, -, -, -, hfr⟩ := hl
      unfold GState.writers; rw [hfr.pend]
    rw [GState.callW_nil_of_writers hw]
    obtain ⟨⟨r₁, hr₁⟩, hok₁⟩ := hl.recordOKAt
    exact ⟨hd₁, hV₁, hx₁, ht₁, PhaseFacts.del_of hd₁ hr₁ hok₁
      (fun x hx => hl.runPublic hsh hd hr hr₁ hpub hx) (hl.runBytes hsh hd hV hx hr hr₁ hpub hB)
      fun hrs => hl.shape hsh hd₁ hrs⟩
  · -- the exit
    obtain ⟨hinv, -⟩ := hF
    obtain rfl : E' = E := hdel (.inr (.inr ⟨i, hfn⟩))
    have hW := hinv.1.idx
    subst hW
    obtain ⟨hd₁, hx₁, hV₁, ht₁⟩ := hfn.cut hd hx hV ht
    have hw : s₁.g.writers = s.g.writers := by
      obtain ⟨-, hfr⟩ := hfn
      unfold GState.writers; rw [hfr.pend]
    rw [GState.callW_nil_of_writers hw]
    exact ⟨hd₁, hV₁, hx₁, ht₁, trivial⟩

/-- **Another thread's edge keeps the cut invariant**: the discipline
(`DisciplineS.otherStepT`), the layout, exempt arrays and tokens
(`OtherStepT.laidE`); at an open release the opening facts
(`RelOpen.env`); during the call's deletion the run at the moved cursor
(`DelsEdit.cursor_run`), its record (`EnvStepX.recordOKAt`), its reach
public (`OtherStepT.runPublic`) and the structure (`EnvE_RDAt.shape`). -/
theorem PhaseCut.env {E W : List Nat} {φ φ₁ : PhaseRD} {c p : Nat → Nat} {s s₁ : RunState}
    (step : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s₁) (frame : EnvE_RD tid W φ c p s s₁ φ₁)
    (hcut : PhaseCut A Q P tid hf E W φ s) :
    PhaseCut A Q P tid hf E (s₁.g.keepW W) φ₁ s₁ := by
  obtain ⟨hd, hV, hx, ht, hF⟩ := hcut
  have hd₁ := hd.otherStepT step
  obtain ⟨hx₁, hV₁, ht₁⟩ := step.laidE hd hx hV ht
  refine ⟨hd₁, hV₁, hx₁, ht₁, ?_⟩
  rcases frame with ⟨ψ, ψ₁, rfl, rfl, rfl, hfr⟩ | ⟨e, a, i, i₁, rfl, rfl, hfr, he, hc⟩
  · cases ψ₁ with
    | idle => trivial
    | rel a rcT t => exact RelOpen.env hF step hfr hd
  · obtain ⟨hinv, hok, r, hr, hpub, hB⟩ := hF
    have hsh := hinv.1
    have hW := hsh.idx
    subst hW
    have hr₁ := DelsEdit.cursor_run hr he hc
    have hok₁ : RecordOKAt tid i₁ s₁.g :=
      step.step.recordOKAt hd.inv hd.deletions hd₁.inv hd₁.deletions hr hr₁ hok
    exact PhaseFacts.del_of hd₁ hr₁ hok₁ (step.runPublic hd hr he hc hpub)
      (step.runBytes hd hV hr hB) fun hrs => EnvE_RDAt.shape step hfr he hc hsh hok₁ hd₁ hrs

/-- **The cut invariant at the end of the call's sequenced release with its
deletion** (`PhaseCut.own`, `PhaseCut.env`), the exempt arrays `Ex pre`
after each prefix `pre`: an own base edge meets its layout obligations
(`hbase`), a deletion edge (`hdel`) and another thread's edge (`henv`)
keep the exempt arrays. -/
theorem SeqRD.phase {W : List Nat} {φ φₑ : PhaseRD} {s : RunState} {tr : List RunStep}
    (h : SeqRD A Ψ Q₀ Q P tid hf W φ s tr φₑ)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (Ex : List RunStep → List Nat)
    (hbase : ∀ pre post c p s₁ ψ ψ₁, tr = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnE_R A Ψ Q₀ Q tid hf (GRunS.endW W s pre) ψ c p (RunStep.last s pre) s₁ ψ₁ →
      OwnLayOb A hf (Ex pre) (Ex (pre ++ [⟨true, c, p, s₁⟩])) (RunStep.last s pre) s₁)
    (hdel : ∀ pre post c p s₁, tr = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnDelEdge A tid c p (RunStep.last s pre) s₁ → Ex (pre ++ [⟨true, c, p, s₁⟩]) = Ex pre)
    (henv : ∀ pre post c p s₁, tr = pre ++ ⟨false, c, p, s₁⟩ :: post →
      Ex (pre ++ [⟨false, c, p, s₁⟩]) = Ex pre)
    (hcut : PhaseCut A Q P tid hf (Ex []) W φ s) :
    PhaseCut A Q P tid hf (Ex tr) (GRunS.endW W s tr) φₑ (RunStep.last s tr) := by
  induction h generalizing Ex with
  | done => exact hcut
  | @own W φ φ₁ φₑ c p s s₁ tr step seqCheck _ _ _ ih =>
    exact ih (fun l => Ex (⟨true, c, p, s₁⟩ :: l))
      (fun pre post c' p' u₁ ψ ψ₁ e => hbase (⟨true, c, p, s₁⟩ :: pre) post c' p' u₁ ψ ψ₁
        (by rw [e, List.cons_append]))
      (fun pre post c' p' u₁ e => hdel (⟨true, c, p, s₁⟩ :: pre) post c' p' u₁
        (by rw [e, List.cons_append]))
      (fun pre post c' p' u₁ e => henv (⟨true, c, p, s₁⟩ :: pre) post c' p' u₁
        (by rw [e, List.cons_append]))
      (PhaseCut.own step seqCheck hQ₀ hM (fun ψ ψ₁ hs => hbase [] tr c p s₁ ψ ψ₁ rfl hs)
        (hdel [] tr c p s₁ rfl) hcut)
  | @env W φ φ₁ φₑ c p s s₁ tr step frame _ ih =>
    exact ih (fun l => Ex (⟨false, c, p, s₁⟩ :: l))
      (fun pre post c' p' u₁ ψ ψ₁ e => hbase (⟨false, c, p, s₁⟩ :: pre) post c' p' u₁ ψ ψ₁
        (by rw [e, List.cons_append]))
      (fun pre post c' p' u₁ e => hdel (⟨false, c, p, s₁⟩ :: pre) post c' p' u₁
        (by rw [e, List.cons_append]))
      (fun pre post c' p' u₁ e => henv (⟨false, c, p, s₁⟩ :: pre) post c' p' u₁
        (by rw [e, List.cons_append]))
      (by rw [show Ex [⟨false, c, p, s₁⟩] = Ex [] from henv [] tr c p s₁ rfl]
          exact PhaseCut.env step frame hcut)

/-- **The cut invariant at every cut** (`SeqRD.phase` on the prefix,
`GRunS.SeqOn.append_iff`): after a prefix `tr₁`, at the phase the prefix
reaches. -/
theorem SeqRD.phase_cut {W : List Nat} {φ φₑ : PhaseRD} {s : RunState}
    {tr₁ tr₂ : List RunStep} (h : SeqRD A Ψ Q₀ Q P tid hf W φ s (tr₁ ++ tr₂) φₑ)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (Ex : List RunStep → List Nat)
    (hbase : ∀ pre post c p s₁ ψ ψ₁, tr₁ ++ tr₂ = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnE_R A Ψ Q₀ Q tid hf (GRunS.endW W s pre) ψ c p (RunStep.last s pre) s₁ ψ₁ →
      OwnLayOb A hf (Ex pre) (Ex (pre ++ [⟨true, c, p, s₁⟩])) (RunStep.last s pre) s₁)
    (hdel : ∀ pre post c p s₁, tr₁ ++ tr₂ = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnDelEdge A tid c p (RunStep.last s pre) s₁ → Ex (pre ++ [⟨true, c, p, s₁⟩]) = Ex pre)
    (henv : ∀ pre post c p s₁, tr₁ ++ tr₂ = pre ++ ⟨false, c, p, s₁⟩ :: post →
      Ex (pre ++ [⟨false, c, p, s₁⟩]) = Ex pre)
    (hcut : PhaseCut A Q P tid hf (Ex []) W φ s) :
    ∃ φₘ, SeqRD A Ψ Q₀ Q P tid hf W φ s tr₁ φₘ ∧
      PhaseCut A Q P tid hf (Ex tr₁) (GRunS.endW W s tr₁) φₘ (RunStep.last s tr₁) := by
  obtain ⟨φₘ, h₁, -⟩ := GRunS.SeqOn.append_iff.mp h
  have e : ∀ {pre post : List RunStep} {st : RunStep}, tr₁ = pre ++ st :: post →
      tr₁ ++ tr₂ = pre ++ st :: (post ++ tr₂) := fun e => by
    rw [e, List.append_assoc, List.cons_append]
  exact ⟨φₘ, h₁, SeqRD.phase h₁ hQ₀ hM Ex
    (fun pre post c p s₁ ψ ψ₁ h' => hbase pre (post ++ tr₂) c p s₁ ψ ψ₁ (e h'))
    (fun pre post c p s₁ h' => hdel pre (post ++ tr₂) c p s₁ (e h'))
    (fun pre post c p s₁ h' => henv pre (post ++ tr₂) c p s₁ (e h')) hcut⟩

/-- **The cut invariant with no exempt arrays** (`SeqRD.phase_cut` at
`Ex := []`): each own base edge meets the plain layout's obligations. -/
theorem SeqRD.phase_cut_nil {W : List Nat} {φ φₑ : PhaseRD} {s : RunState}
    {tr₁ tr₂ : List RunStep} (h : SeqRD A Ψ Q₀ Q P tid hf W φ s (tr₁ ++ tr₂) φₑ)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hbase : ∀ pre post c p s₁ ψ ψ₁, tr₁ ++ tr₂ = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnE_R A Ψ Q₀ Q tid hf (GRunS.endW W s pre) ψ c p (RunStep.last s pre) s₁ ψ₁ →
      OwnLayOb A hf [] [] (RunStep.last s pre) s₁)
    (hcut : PhaseCut A Q P tid hf [] W φ s) :
    ∃ φₘ, SeqRD A Ψ Q₀ Q P tid hf W φ s tr₁ φₘ ∧
      PhaseCut A Q P tid hf [] (GRunS.endW W s tr₁) φₘ (RunStep.last s tr₁) :=
  SeqRD.phase_cut h hQ₀ hM (fun _ => []) hbase (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) hcut

/-- **The cut invariant at the opening of a release** from the opening
certificate (`OpenCert.relOpen`), the record's target shared supplied
(`SeqR.open_shared` gives it from the discipline at the certificate's
entry). -/
theorem PhaseCut.of_open {E W : List Nat} {s : RunState} {a : Nat} {rcT : Int} {t : Bool}
    (hd : DisciplineS Q P hf W s) (hV : s.LaidE A hf E) (hx : ∀ d ∈ E, CallExcl s d)
    (ht : s.g.TokensOK) (hO : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t))
    (hsh : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false) :
    PhaseCut A Q P tid hf E W (.base (.rel a rcT t)) s :=
  ⟨hd, hV, hx, ht, hO.relOpen hsh⟩

/-- **The cut invariant at `idle`**: the discipline, the layout, exempt
arrays and tokens. -/
theorem PhaseCut.of_idle {E W : List Nat} {s : RunState}
    (hd : DisciplineS Q P hf W s) (hV : s.LaidE A hf E) (hx : ∀ d ∈ E, CallExcl s d)
    (ht : s.g.TokensOK) : PhaseCut A Q P tid hf E W (.base .idle) s :=
  ⟨hd, hV, hx, ht, trivial⟩

/-- **The record invariant from the cut invariant** (`RecordJ`): the
global invariant and the deletions' shape from the discipline, the run at
the cursor and its record from the deletion's facts. -/
theorem PhaseCut.recordJ {E W : List Nat} {φ : PhaseRD} {s : RunState}
    (h : PhaseCut A Q P tid hf E W φ s) : RecordJ tid φ s.g := by
  intro a i e
  subst e
  obtain ⟨hd, -, -, -, -, hok, r, hr, -⟩ := h
  exact ⟨hd.inv, hd.deletions, ⟨r, hr⟩, hok⟩

/-! ## The drop's domain at an open release -/

/-- **What the drop's domain asks of what it can exhaust, beyond the
cut** (not trusted): each, but the root, packable, and none a task. The
cut derives the first at profiles whose top is at most `2 ^ 48`
(`PhaseCut.exhausts_packable`); the second is open while task
deactivation is not modelled (`DelKind` excludes tasks from the split
deletion's steps, which is no fact of a cut). -/
def DropScope (H : LeanHeap) (a : Nat) : Prop :=
  (∀ c, DropExhausts H a c → c ≠ a → Packable c) ∧
  (∀ c o, DropExhausts H a c → H c = some o → ∀ size fs, o.2 ≠ .sealed .task size fs)

/-- **The drop's domain at an open release, from the cut** (not trusted):
at the call's open release of `a`, the drop of the record's reference
(`own := single a`) is in its domain over the global invariant
(`DropPreGlobal`), given allocator backing at what the drop can exhaust
(`hback`; from the whole heap's, `PhaseCut.release_dropPreGlobal_backed`)
and the drop's scope (`DropScope`). The cut carries the record's target shared
(`RelOpen.shared`): the check opens a record only in the split band, at
a negative count, and other threads' steps keep it shared, so a
single-threaded root is no case of this lemma. The single-threaded last
drop at `1` is the call's own whole drop of a reference it holds, whose
domain is `DisciplineP.dropPreGlobal`'s; the record's own final landing,
at `-1`, is `OwnRel.final`. The tests reach it at `-1` only
(`tests/LeanObjectModelTests/DelPhase.lean`, on the interleaved deletion's
run): the fixtures with a record in the band above
`LEAN_RC_STICKY_DROP` (`tests/LeanObjectModelTests/OwnRel.lean`) give
their bytes only the count word, not a layout, so no cut invariant holds
at them. The record's reference returned to the call
keeps the discipline (`DisciplineS.unpark`), the index empty
(`RelOpen.idx`);
what owning edges reach from `a` is shared, off the deletion list and
unmarked (`DisciplineS.reach_shared`, the record's `pendPublic`), so
visible and no exempt array, which the call holds at `1`
(`DisciplineP.dropPreGlobal_laidOff`). -/
theorem PhaseCut.release_dropPreGlobal {E W : List Nat} {s : RunState} {a : Nat} {rcT : Int}
    {t : Bool} (cut : PhaseCut A Q P tid hf E W (.base (.rel a rcT t)) s)
    (hback : ∀ c o, DropExhausts s.g.V.heap a c → s.g.V.heap c = some o → AllocBacked s.g.V c o)
    (scope : DropScope s.g.V.heap a) :
    DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd := by
  obtain ⟨hd, hV, hx, -, hR⟩ := cut
  have hR : RelOpen tid a W s := hR
  obtain ⟨o, ho, hsh⟩ := hR.shared
  have hW := hR.idx
  subst hW
  have hrec : .release tid a ∈ s.g.pend :=
    List.count_pos_iff.mp (by rw [hR.recs a]; simp)
  have hdu := (DisciplineS.iff_nil (by exact hR.noWin)).mp (hd.unpark hrec ⟨o, ho, hsh⟩)
  have hph := GState.pendHeld_erase_release hrec
  have hpa : 1 ≤ s.g.pendHeld a := by have := hph a; simp [single] at this; omega
  have hheld : 1 ≤ s.g.held a := by have := hd.committed a; omega
  have haD : a ∉ s.g.D := (hd.inv.1.held_live hheld).1
  have hpub : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x →
      ¬ s.g.Marked x ∧ ¬ s.g.Reserved x :=
    fun x hx => hd.pendPublic x (hx.trans_roots fun r hr => .root (by subst hr; exact .inl hpa))
  have hX : ∀ c, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) c →
      ¬ (c ∈ s.g.D ∨ ¬ Visible hf s c ∨ c ∈ E) := fun c hc => by
    obtain ⟨⟨oc, hoc, hsc⟩, hcD⟩ :=
      hd.reach_shared ⟨o, ho, hsh⟩ haD (fun x hx => (hpub x hx).1) hc
    have hv : Visible hf s c := hc.trans_roots fun r e => by
      subst e; exact .root (.inr ⟨⟨o, ho, hsh, .inr (hpub _ (.root rfl)).1⟩, haD⟩)
    rintro (h | h | h)
    · exact hcD h
    · exact h hv
    · obtain ⟨o', ho', h1⟩ := (hx c h).obj
      rw [hoc] at ho'; cases ho'
      rw [h1] at hsc; exact absurd hsc (by decide)
  have hpre := DisciplineP.dropPreGlobal_laidOff
    (s := ⟨{ s.g with pend := s.g.pend.erase (.release tid a) }, fun q => s.mine q + single a q,
      s.mineTok, s.hfTok, s.callWin⟩) hdu hV.1 (by show 1 ≤ s.mine a + single a a; simp [single]) hX
    fun c hc o' ho' => ⟨hback c o' hc ho', scope.1 c hc, scope.2 c o' hc ho'⟩
  obtain ⟨h1, h2, -, h4⟩ := hpre
  exact ⟨h1, fun q => Nat.le_trans (Nat.le_add_left _ _) (h2 q), by simp [single], h4⟩

/-- `PhaseCut.release_dropPreGlobal` with the whole heap allocator-backed
(`HeapBacked`): what the drop can exhaust has a tracked count, so a
nonzero one (`DropExhausts.tracked`). -/
theorem PhaseCut.release_dropPreGlobal_backed {E W : List Nat} {s : RunState} {a : Nat}
    {rcT : Int} {t : Bool} (cut : PhaseCut A Q P tid hf E W (.base (.rel a rcT t)) s)
    (hB : HeapBacked s) (scope : DropScope s.g.V.heap a) :
    DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd :=
  cut.release_dropPreGlobal (fun c o hc ho => hB c o ho fun h0 => by
    have := hc.tracked ho; rw [h0] at this; exact absurd this (by decide)) scope

/-- **Packable from the cut**, at a profile whose top is at most `2 ^ 48`:
every object of the view lies below the top (`LeanHeap.LaidOff.ok`), and
`AddrProfile.packable_of_le`. -/
theorem PhaseCut.exhausts_packable {E W : List Nat} {φ : PhaseRD} {s : RunState} {a : Nat}
    (cut : PhaseCut A Q P tid hf E W φ s) (hA : A.top ≤ 2 ^ 48) :
    ∀ c, DropExhausts s.g.V.heap a c → c ≠ a → Packable c := fun c hc _ => by
  cases hc with
  | mk _ ho =>
    obtain ⟨hok, h8⟩ := cut.2.1.1.1.ok ho
    exact AddrProfile.packable_of_le hA (by omega) hok.2.2

/-- **The drop's domain at an open release, at a profile whose top is at
most `2 ^ 48`** (`PhaseCut.release_dropPreGlobal`, packability from the
cut, `PhaseCut.exhausts_packable`): the address bound discharges
packability only; backing at what the drop can exhaust (`hback`) and that
it exhausts no task (`htask`) remain premises. -/
theorem PhaseCut.release_dropPreGlobal_top {E W : List Nat} {s : RunState} {a : Nat} {rcT : Int}
    {t : Bool} (cut : PhaseCut A Q P tid hf E W (.base (.rel a rcT t)) s)
    (hA : A.top ≤ 2 ^ 48)
    (hback : ∀ c o, DropExhausts s.g.V.heap a c → s.g.V.heap c = some o → AllocBacked s.g.V c o)
    (htask : ∀ c o, DropExhausts s.g.V.heap a c → s.g.V.heap c = some o →
      ∀ size fs, o.2 ≠ .sealed .task size fs) :
    DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd :=
  cut.release_dropPreGlobal hback ⟨cut.exhausts_packable hA, htask⟩

/-- **The drop's domain at an open release reached along a run**: a
`SeqRD` run ending at an open release, the cut invariant at its end from
its first cut (`SeqRD.phase`, with its premises), allocator backing from
the run (`SeqRD.heapBacked`: backing at the run's start, and the other
threads' edges keeping it), then `PhaseCut.release_dropPreGlobal_backed`,
which still asks the drop's scope (`DropScope`) at the run's end.
At a cut inside a longer run, `GRunS.SeqOn.append_iff` gives the prefix. -/
theorem SeqRD.release_dropPreGlobal {W : List Nat} {φ : PhaseRD} {s : RunState}
    {tr : List RunStep} {a : Nat} {rcT : Int} {t : Bool}
    (h : SeqRD A Ψ Q₀ Q P tid hf W φ s tr (.base (.rel a rcT t)))
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (Ex : List RunStep → List Nat)
    (hbase : ∀ pre post c p s₁ ψ ψ₁, tr = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnE_R A Ψ Q₀ Q tid hf (GRunS.endW W s pre) ψ c p (RunStep.last s pre) s₁ ψ₁ →
      OwnLayOb A hf (Ex pre) (Ex (pre ++ [⟨true, c, p, s₁⟩])) (RunStep.last s pre) s₁)
    (hdel : ∀ pre post c p s₁, tr = pre ++ ⟨true, c, p, s₁⟩ :: post →
      OwnDelEdge A tid c p (RunStep.last s pre) s₁ → Ex (pre ++ [⟨true, c, p, s₁⟩]) = Ex pre)
    (henv : ∀ pre post c p s₁, tr = pre ++ ⟨false, c, p, s₁⟩ :: post →
      Ex (pre ++ [⟨false, c, p, s₁⟩]) = Ex pre)
    (hcut : PhaseCut A Q P tid hf (Ex []) W φ s) (hB : HeapBacked s)
    (hk : ∀ (pre post : List RunStep) (c p : Nat → Nat) (u₁ : RunState),
      tr = pre ++ ⟨false, c, p, u₁⟩ :: post → (RunStep.last s pre).g.BackingKept u₁.g)
    (scope : DropScope (RunStep.last s tr).g.V.heap a) :
    DropPreGlobal A (RunStep.last s tr).g.held (single a) (RunStep.last s tr).g.L
      (RunStep.last s tr).g.D a (RunStep.last s tr).g.V (RunStep.last s tr).g.rd :=
  (SeqRD.phase h hQ₀ hM Ex hbase hdel henv hcut).release_dropPreGlobal_backed
    (SeqRD.heapBacked h hB hk) scope

end Cut

end LeanObjectModel
