/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnApply
import LeanObjectModelTests.RelySteps

/-!
# A call's run among other threads, lifted (`CallLiftI.lean`)

Non-vacuity of `ILifts`, `ILifts.run` and `ILiftsAt`:
- **another thread's allocation while the call holds a raw block**: the
  call allocates `(0x40, 8)`, another thread allocates `(0x80, 8)` in
  front of it in the global raw list (`AllocStep.otherStep`), and the
  call frees its block: what the lift asks holds after every other
  threads' step leaving that view (`ILifts`), and along the allocation
  (`IEnvSteps`) the run lifts (`ILifts.run`) to a run of own and other
  steps whose end holds the other thread's block as a token and not the
  call's as a raw one (`RunState.liftIn`: the call's token no longer in
  front of the others', which `RunState.lift` could not state); the
  same from the generic lift (`IRun.iLifts`), the free's domain derived
  at the restart after the allocation (`restarts`, `liftAt_none`);
- **a code whose contract is another thread's release** (`relSpecI`:
  sequentially a no-op, among other threads also the release of a
  reference to `rC` observed as the other threads' event,
  `[.env V' rd']`, the outcome `relSpec` of `OwnApply.lean` claimed as a
  sequential one, `rel_not_legal`): legal among other threads
  (`CodeSpec.LegalI`), its contract among other threads met at every
  entry `apply_oversat` builds from `rs` (`relLifts`, the release
  `OtherStep.releaseLive`), so every arm of `ApplyDom` for
  `lean_apply_2(rC, box 0, box 3)` holds (`rDom`: at the lifted end of
  both executions, the drop of `rC` after the call and the application
  of the result to the rest), the release's run reaches `rC` at `-2`
  (`ILiftsAt.codeRunsAt`, `CodeRunsAt.run`), and the contract holds too
  at an entry of the same view and bytes where no other thread can
  release (`rRetainRelease`, the release asking nothing there);
- **a rejected event**: an other threads' event changing an object the
  call holds single-threaded is no step of theirs (`OtherStep.notHeld`),
  so no observation with it is one the other threads' steps take
  (`IEnvSteps` fails at every run state), and `ILifts.run` builds no run
  for it (`ILifts` asks nothing after it).
-/

namespace LeanObjectModelTests.CallLiftI

open LeanObjectModel LeanObjectModelTests

private abbrev A : AddrProfile := .aarch64_va48

/-- An operation of a call holding nothing, in an empty heap, is in its
domain at any state: every clause asks of a held or retained object. -/
theorem stepOK_empty {Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState}
    {s t : CallState} (h0 : ∀ q, s.held q = 0) (hH : ∀ a, s.view.heap a = none) :
    LiftStepOK Q hf G σ s t := by
  unfold LiftStepOK
  refine ⟨fun a n _ hi _ => ?_, fun a ha => ?_, fun a o o' ha => ?_, fun a o ha => ?_⟩
  · obtain ⟨o, ho, -⟩ := hi; rw [hH] at ho; cases ho
  all_goals exact absurd ha (by rw [h0]; exact Nat.lt_irrefl 0)

/-- An operation of a call holding nothing, in an empty heap, records
no skip. -/
theorem skips_empty {s t : CallState} {K : List InFlight} (h0 : ∀ q, s.held q = 0)
    (hH : ∀ a, s.view.heap a = none) (h : CallStepSkips s t K) : K = [] := by
  rcases h with ⟨a, _, o, ho, -⟩ | ⟨a, ha, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [hH] at ho; cases ho
  · exact absurd ha (by rw [h0]; exact Nat.lt_irrefl 0)
  all_goals rfl

/-! ## Another thread's allocation while the call holds a raw block -/

namespace RawBeside

open LeanObjectModelTests.RelySteps.AllocLifecycle (V V₁ a₀ discipline wf)

/-- After the other thread's allocation, in front of the call's. -/
def W₂ : AllocView := { V₁ with pending := (0x80, 8) :: V₁.pending }

/-- After the call frees its block. -/
def W₃ : AllocView := { W₂ with pending := W₂.pending.erase (0x40, 8) }

def t₁ (rd : ByteReader) : CallState := ⟨V₁, rd, argRefs [], [(0x40, 8)], []⟩

def t₃ (rd : ByteReader) : CallState := ⟨W₃, rd, argRefs [], [(0x40, 8)].erase (0x40, 8), []⟩

/-- The events: the call's allocation, the other thread's, the call's free. -/
def evs (rd : ByteReader) : List CallEvent := [.own (t₁ rd), .env W₂ rd, .own (t₃ rd)]

theorem argRefs_nil (q : Nat) : argRefs [] q = 0 := by simp [argRefs]

theorem V_none (a : Nat) : V.heap a = none := by simp [V, LeanHeap.ofList]

theorem step₁ {E : RuntimeEnv A} (hE : E.Fresh 0x40 8) (rd : ByteReader) :
    CallStep E (fun _ => False) (CallState.entry [] V rd) (t₁ rd) :=
  .alloc (p := 0x40) (n := 8) (by unfold Packable; decide) (by decide) (by decide)
    ⟨by decide, hE, by decide, ⟨(fun a o h => by simp [CallState.entry, V, LeanHeap.ofList] at h),
      by simp [CallState.entry, V], by simp [CallState.entry, V]⟩, rfl, fun _ _ => rfl⟩

theorem step₃ {E : RuntimeEnv A} (rd : ByteReader) :
    CallStep E (fun _ => False) ((t₁ rd).withView W₂ rd) (t₃ rd) :=
  .freeRaw List.mem_cons_self (fun _ _ => rfl)

theorem irun {E : RuntimeEnv A} (hE : E.Fresh 0x40 8) (rd : ByteReader) :
    IRun E (fun _ => False) (CallState.entry [] V rd) (evs rd) (t₃ rd) :=
  .own (step₁ hE rd) (.env (.own (step₃ rd) (.nil _)))

/-- The other thread's allocation from a state at `t₁`, in front of the
global raw list. -/
def σ₂ (σ₁ : RunState) : RunState :=
  ⟨{ σ₁.g with V := W₂, raw := (0x80, 8) :: σ₁.g.raw }, σ₁.mine, σ₁.mineTok, σ₁.hfTok, σ₁.callWin⟩

/-- At the end: the other thread's block still a token of some thread,
the call's no longer a raw one. -/
def Fin (τ : RunState) (_ : CallState) : Prop :=
  (0x80, 8) ∈ τ.g.raw ++ τ.g.resv ∧ (0x40, 8) ∉ τ.g.raw

/-- What the lift asks: the call's operations in their domains, and at
the end, after every other threads' step to `W₂`, `Fin`. -/
theorem ilifts (rd : ByteReader) :
    ILifts A [] (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => False) Fin (a₀ rd)
      (CallState.entry [] V rd) (evs rd) := by
  refine ⟨GState.callIdle_nil rfl, stepOK_empty argRefs_nil V_none, fun K₂ hS _ _ _ => ?_⟩
  obtain rfl := skips_empty argRefs_nil V_none hS
  intro c p σ' hO _ _ _ _ _
  refine ⟨GState.callIdle_of_filter (by rw [hO.callMarks]; rfl), stepOK_empty argRefs_nil (fun a => by
      show W₂.heap a = none; exact V_none a), fun K₃ _ _ _ ht₃ => ⟨ht₃.2.2.2 _ (by
        show (0x80, 8) ∈ W₃.pending; decide), ?_⟩⟩
  simp [RunState.liftIn, tokNext, t₁, t₃, CallState.withView]

/-- The other threads' step the run takes: their allocation of
`(0x80, 8)` in front of the global raw list (`σ₂`). -/
theorem envSteps (rd : ByteReader) :
    IEnvSteps A [] (fun _ => False) (fun _ => False) (fun _ => 0) (a₀ rd) (CallState.entry [] V rd) (evs rd) := by
  intro K₂ hS hd₁ _ _
  obtain rfl := skips_empty argRefs_nil V_none hS
  let σ₁ := (a₀ rd).liftIn [] (t₁ rd) (tokNext [] [(0x40, 8)] []) (tokNext [] [] [])
  have hraw₁ : σ₁.g.raw = [(0x40, 8)] := by simp [σ₁, RunState.liftIn, tokNext]
  have hresv₁ : σ₁.g.resv = [] := by simp [σ₁, RunState.liftIn, tokNext]
  have hstep : AllocStep A (fun _ => 0) (fun _ => 0) σ₁.g (σ₂ σ₁).g :=
    .alloc (p := 0x80) (n := 8) (by decide) (by decide)
      ⟨(fun a o h => by
          simp only [σ₁, RunState.liftIn, t₁, V₁] at h; rw [V_none] at h; cases h),
        by simp [σ₁, RunState.liftIn, t₁, V₁, V], by simp [σ₁, RunState.liftIn, t₁, V₁, V]⟩
      rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)
  have hO : OtherStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) σ₁ (σ₂ σ₁) :=
    hstep.otherStep hd₁.inv (GState.not_byteChanged rfl)
      (RunState.consumed_of_nil rfl fun q => by simp [σ₁, RunState.liftIn, t₁, argRefs_nil])
      (RunState.pending_of_nil rfl fun q => by simp [σ₁, RunState.liftIn, t₁, argRefs_nil])
      rfl rfl rfl
      (fun b hb => by
        rcases hb with hb | hb
        · have hb' : b = (0x40, 8) := by simpa [σ₁, RunState.liftIn, t₁] using hb
          subst hb'
          refine ⟨?_, ?_, fun _ _ _ => rfl⟩
          · show ((0x80, 8) :: σ₁.g.raw ++ σ₁.g.resv).count (0x40, 8) = _
            rw [hraw₁, hresv₁]; decide
          · show ((0x80, 8) :: V₁.pending).count (0x40, 8) = V₁.pending.count (0x40, 8)
            decide
        · cases hb)
      rfl (fun _ h => absurd h (GState.not_reserved_nil rfl _))
      (fun _ h => absurd h (GState.not_reserved_nil rfl _))
      hd₁.pendingEdge
  exact ⟨_, _, σ₂ σ₁, hO, rfl, rfl, fun _ _ _ _ _ _ _ _ => trivial⟩

/-- **The run lifts**: from bytes laying out the empty view, the call's
allocation, the other thread's and the call's free are a run of own and
other steps (`ILifts.run`, along the other thread's allocation,
`envSteps`) to a state at the call's last state, where the other
thread's block is still a token and the call's is no raw one. -/
example {E : RuntimeEnv A} (hE : E.Fresh 0x40 8) : ∃ (rd : ByteReader) (c p : Nat → Nat)
    (τ : RunState), GRun (OwnStepM A [] (fun _ => False) (fun _ => False) (fun _ => 0))
      (OtherStep A [] (fun _ => False) (fun _ => 0)) c p (a₀ rd) τ ∧ τ.At (t₃ rd) ∧
      (0x80, 8) ∈ τ.g.raw ++ τ.g.resv ∧ (0x40, 8) ∉ τ.g.raw := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨c, p, τ, hr, hτ, hF⟩ := ILifts.run (fun _ h => h) (fun _ h => h.elim) (irun hE rd)
    (ilifts rd) (envSteps rd) (RunState.at_entry (funext fun q => (argRefs_nil q).symm) fun _ h => h)
    (discipline rd) hV.laid.laidOff
    ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
  exact ⟨rd, c, p, τ, hr, hτ, hF⟩

/-- **At the end of every lifted run**, whatever record of skips each
operation leaves and whichever other threads' step reaches `W₂`
(`ILifts.fin`), the other thread's block is a token and the call's is
no raw one. -/
example {E : RuntimeEnv A} (hE : E.Fresh 0x40 8) : ∃ rd : ByteReader, ∀ τ : RunState,
    ILiftTrace A [] (fun _ => False) (fun _ => False) (fun _ => 0) (a₀ rd) (CallState.entry [] V rd)
      (evs rd) τ → τ.At (t₃ rd) ∧ (0x80, 8) ∈ τ.g.raw ++ τ.g.resv ∧ (0x40, 8) ∉ τ.g.raw := by
  obtain ⟨rd, hV⟩ := wf
  exact ⟨rd, fun τ htr => ILifts.fin (fun _ h => h) (fun _ h => h.elim) (irun hE rd) (ilifts rd) htr
    (RunState.at_entry (funext fun q => (argRefs_nil q).symm) fun _ h => h)
    (discipline rd) hV.laid.laidOff
    ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩⟩

/-! ### The same lift from the generic restart (`IRun.iLifts`) -/

/-- A call holding nothing, with no globals, reads nothing. -/
theorem reads_none {s : CallState} (h0 : ∀ q, s.held q = 0) {c : Nat} :
    ¬ s.Reads (fun _ => False) c := by
  intro h
  induction h with
  | root h => exact h.elim (fun h => by rw [h0] at h; exact Nat.lt_irrefl 0 h) id
  | edge _ _ _ ih => exact ih

/-- The lift's conditions at any state at a call state in an empty heap: its ledger premise from the discipline there
(`Discipline.callReads_of_at`, whatever the ledger), the rest vacuous. -/
theorem liftAt_none {σ : RunState} {s : CallState} (hd : Discipline (fun _ => False) (fun _ => 0) σ)
    (ha : σ.At s) (hH : ∀ a, s.view.heap a = none) :
    LiftAt (fun _ => False) (fun _ => 0) (fun _ => False) σ s :=
  ⟨hd.callReads_of_at ha (fun _ h => h.elim),
    fun c _ o ho _ => (by rw [hH] at ho; cases ho), fun _ h => h.elim, fun _ _ h => h.elim,
    fun c o ho => (by rw [hH] at ho; cases ho)⟩

/-- What the generic lift asks after the other thread's allocation, the
global raw list it changed, and at the end: the lift's conditions at
the state it leaves (`liftAt_none`), and `Fin`. -/
theorem restarts (rd : ByteReader) :
    IRestarts A [] (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => False) Fin (a₀ rd)
      (CallState.entry [] V rd) (evs rd) := by
  intro K₂ hS _ _ _
  obtain rfl := skips_empty argRefs_nil V_none hS
  intro c p σ' _ _ _ hd' _ _ hA'
  refine ⟨fun _ _ _ => liftAt_none hd' hA' fun a => by show W₂.heap a = none; exact V_none a,
    fun K₃ _ _ _ ht₃ => ⟨ht₃.2.2.2 _ (by show (0x80, 8) ∈ W₃.pending; decide), ?_⟩⟩
  simp [RunState.liftIn, tokNext, t₁, t₃, CallState.withView]

/-- **The lift's ask from the generic restart** (`IRun.iLifts`): the
call's operations' domains derived, the one after the other thread's
allocation (the global raw list changed) at the state that allocation
leaves, restarted there; with `envSteps`, the run lifts (`ILifts.run`). -/
example {E : RuntimeEnv A} (hE : E.Fresh 0x40 8) : ∃ (rd : ByteReader) (c p : Nat → Nat)
    (τ : RunState), GRun (OwnStepM A [] (fun _ => False) (fun _ => False) (fun _ => 0))
      (OtherStep A [] (fun _ => False) (fun _ => 0)) c p (a₀ rd) τ ∧ τ.At (t₃ rd) ∧
      (0x80, 8) ∈ τ.g.raw ++ τ.g.resv ∧ (0x40, 8) ∉ τ.g.raw := by
  obtain ⟨rd, hV⟩ := wf
  have ha := RunState.at_entry (κ := a₀ rd) (xs := []) (funext fun q => (argRefs_nil q).symm) fun _ h => h
  have ht : (a₀ rd).g.TokensOK :=
    ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
  have hI := (irun hE rd).iLifts (Ψ := []) (fun _ h => h) ha (discipline rd) hV.laid.laidOff ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ _ => liftAt_none (discipline rd) ha V_none)
    (fun _ _ h => nomatch h) (restarts rd)
  obtain ⟨c, p, τ, hr, hτ, hF⟩ := ILifts.run (fun _ h => h) (fun _ h => h.elim) (irun hE rd)
    hI (envSteps rd) ha (discipline rd) hV.laid.laidOff ht
  exact ⟨rd, c, p, τ, hr, hτ, hF⟩

/-! ### A mark followed by an operation (`IRun.iLifts`)

The call's `lean_mark_mt` of the scalar `1` (the fast path), then its
allocation of `(0x40, 8)`: the generic lift restarts at the end of every
mark segment (`IRestarts`' mark case), asks the lift's conditions there
for the operation that follows (`liftAt_none`), derives the
allocation's domain, and the run lifts end to end (`ILifts.run`, along
the segment the fast path takes). -/

/-- The events: the call's mark of `1`, then its allocation. -/
def evsM (rd : ByteReader) : List CallEvent := [.mark 1 [] V rd, .own (t₁ rd)]

/-- The mark of a scalar returns at once: a contract run. -/
theorem irunM {E : RuntimeEnv A} (hE : E.Fresh 0x40 8) (rd : ByteReader) :
    IRun E (fun _ => False) (CallState.entry [] V rd) (evsM rd) (t₁ rd) :=
  .mark (.inl (by decide)) (by decide)
    ⟨.inl (by decide), fun _ _ _ _ o ho => by
      have : V.heap _ = some o := ho; rw [V_none] at this; cases this⟩
    (fun _ => ⟨rfl, rfl⟩)
    ⟨{ MarkWalk.start V.heap 1 with todo := [] },
      .step (.skip rfl (.inl (by decide))) (.refl _), rfl, rfl,
      (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (.own (step₁ hE rd) (.nil _))

/-- At the end: the call's block is a raw one. -/
def FinM (τ : RunState) (_ : CallState) : Prop := (0x40, 8) ∈ τ.g.raw

/-- What the generic lift asks: after every mark segment, the lift's
conditions for the allocation that follows (`liftAt_none`), and `FinM`
at the end, whatever record of skips the allocation leaves. -/
theorem restartsM (rd : ByteReader) :
    IRestarts A [] (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => False) FinM (a₀ rd)
      (CallState.entry [] V rd) (evsM rd) := by
  refine ⟨.inr fun _ _ _ _ h => h, fun τ _ hV _ hd' _ _ hA' => ?_⟩
  refine ⟨fun _ _ _ => liftAt_none hd' hA' fun a => V_none a, fun K₂ _ _ _ _ => ?_⟩
  show FinM _ _
  simp [FinM, RunState.liftIn, tokNext, t₁, CallState.withView, CallState.entry]

/-- **A mark followed by an operation lifts end to end**: the generic
lift (`IRun.iLifts`) meets `ILifts` from the restart, and along the
fast path's segment (`τ = σ`) the run lifts (`ILifts.run`) to a state
at the call's last state, holding its block. -/
example {E : RuntimeEnv A} (hE : E.Fresh 0x40 8) : ∃ (rd : ByteReader) (c p : Nat → Nat)
    (τ : RunState), GRun (OwnStepM A [] (fun _ => False) (fun _ => False) (fun _ => 0))
      (OtherStep A [] (fun _ => False) (fun _ => 0)) c p (a₀ rd) τ ∧ τ.At (t₁ rd) ∧
      (0x40, 8) ∈ τ.g.raw := by
  obtain ⟨rd, hV⟩ := wf
  have ha := RunState.at_entry (κ := a₀ rd) (xs := []) (funext fun q => (argRefs_nil q).symm) fun _ h => h
  have ht : (a₀ rd).g.TokensOK :=
    ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
  have hI := (irunM hE rd).iLifts (Ψ := []) (fun _ h => h) ha (discipline rd) hV.laid.laidOff ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (restartsM rd)
  have hE' : IEnvSteps A [] (fun _ => False) (fun _ => False) (fun _ => 0) (a₀ rd) (CallState.entry [] V rd) (evsM rd) :=
    ⟨a₀ rd, ⟨GState.callIdle_nil rfl, GState.callIdle_nil rfl, .inl ⟨.inl (by decide), by decide, rfl, rfl⟩⟩,
      rfl, rfl, fun _ _ _ _ _ _ _ _ => trivial⟩
  obtain ⟨c, p, τ, hr, hτ, hF⟩ := ILifts.run (fun _ h => h) (fun _ h => h.elim) (irunM hE rd)
    hI hE' ha (discipline rd) hV.laid.laidOff ht
  exact ⟨rd, c, p, τ, hr, hτ, hF⟩

/-- **The fast path's segment is the contract's mark event, from the
layout** (`MarkSegment.iRun_of_laid`): the empty segment of the mark of
the scalar `1` gives `irunM`'s contract run, its `MarkMtPre` the
segment's (a scalar root, its `MarkSet` empty) and its scalar premise
the layout's. -/
example {E : RuntimeEnv A} (hE : E.Fresh 0x40 8) : ∃ rd : ByteReader,
    IRun E (fun _ => False) (CallState.entry [] V rd) (evsM rd) (t₁ rd) := by
  obtain ⟨rd, hV⟩ := wf
  have ha := RunState.at_entry (κ := a₀ rd) (xs := []) (funext fun q => (argRefs_nil q).symm) fun _ h => h
  have hS : MarkSegment A [] (fun _ => False) (fun _ => False) (fun _ => 0) 1 [] (a₀ rd) (a₀ rd) :=
    ⟨GState.callIdle_nil rfl, GState.callIdle_nil rfl, .inl ⟨.inl (by decide), by decide, rfl, rfl⟩⟩
  exact ⟨rd, hS.iRun_of_laid (fun _ h => h) (fun _ h => h.elim) (discipline rd) hV.laid.laidOff ha
    (.inl (by decide)) (.own (step₁ hE rd) (.nil _))⟩

end RawBeside

/-! ### A run of other threads' changes alone: no lift condition asked

The generic lift asks `LiftAt` only where an operation of the call's
follows, and idleness and packability only of a run with one. Here the
call's globals are every address (`G := fun _ => True`) and it holds
nothing, so `LiftAt` fails at the run's start and at its end (no root
for address `0`); the run of the other thread's allocation alone still
lifts, to a state at the call's last state. -/

namespace EnvOnly

open LeanObjectModelTests.RelySteps.AllocLifecycle (V V₁ a₀ a₁ alloc discipline wf)
open RawBeside (V_none)

/-- No state at a call state in an empty heap meets the lift's
conditions when every address is a global and none is held. -/
theorem not_liftAt {Q : Nat → Prop} {σ : RunState} {s : CallState} (hH : ∀ a, s.view.heap a = none) :
    ¬ LiftAt Q (fun _ => 0) (fun _ => True) σ s := fun h => by
  rcases h.roots 0 trivial with h | ⟨⟨_, ho, _⟩, _⟩
  · exact Nat.lt_irrefl 0 h
  · rw [hH] at ho; cases ho

/-- The other thread's allocation of `(0x40, 8)`, an other threads' step. -/
theorem otherStep (rd : ByteReader) :
    OtherStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (a₀ rd) (a₁ rd) :=
  (alloc rd).otherStep (discipline rd).inv (GState.not_byteChanged rfl)
    (RunState.consumed_of_nil rfl fun _ => Nat.zero_le _)
    (RunState.pending_of_nil rfl (fun _ => Nat.zero_le _) rfl fun _ => rfl) rfl rfl rfl
    (fun _ hb => by rcases hb with h | h <;> cases h) rfl
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (.of_nil rfl fun _ _ => by simp [a₀]) rfl (GState.PendKept.of_nil rfl)

/-- **An env-only run lifts with `LiftAt` false at both ends**: the
generic lift (`IRun.iLifts`) asks no lift condition, idleness or
packability of it, and with the other thread's step (`otherStep`) it
runs (`ILifts.run`). -/
example {E : RuntimeEnv A} : ∃ (rd : ByteReader) (c p : Nat → Nat) (τ : RunState),
    ¬ LiftAt (fun _ => False) (fun _ => 0) (fun _ => True) (a₀ rd) (CallState.entry [] V rd) ∧
    GRun (OwnStepM A [] (fun _ => False) (fun _ => False) (fun _ => 0))
      (OtherStep A [] (fun _ => False) (fun _ => 0)) c p (a₀ rd) τ ∧
    τ.At ((CallState.entry [] V rd).withView V₁ rd) ∧
    ¬ LiftAt (fun _ => False) (fun _ => 0) (fun _ => True) τ ((CallState.entry [] V rd).withView V₁ rd) := by
  obtain ⟨rd, hV⟩ := wf
  have ha := RunState.at_entry (κ := a₀ rd) (xs := []) (funext fun q => (LeanObjectModel.argRefs_nil q).symm)
    fun _ h => h
  have ht : (a₀ rd).g.TokensOK :=
    ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
  have hrun : IRun E (fun _ => True) (CallState.entry [] V rd) [.env V₁ rd]
      ((CallState.entry [] V rd).withView V₁ rd) := .env (.nil _)
  have hI := hrun.iLifts (Ψ := []) (Q₀ := fun _ => False) (Fin := fun _ _ => True) (fun _ h => h) ha
    (discipline rd) hV.laid.laidOff ht (fun ⟨_, h, hne⟩ => by simp at h; exact absurd h (hne _ _))
    (fun _ _ h => nomatch h)
    (fun ⟨_, h⟩ => by simp at h) (fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), trivial⟩)
  obtain ⟨c, p, τ, hr, hτ, -⟩ := ILifts.run (fun _ h => h) (fun _ h => h.elim) hrun hI
    ⟨_, _, a₁ rd, otherStep rd, rfl, rfl, fun _ _ _ => trivial⟩ ha (discipline rd) hV.laid.laidOff ht
  exact ⟨rd, c, p, τ, not_liftAt V_none, hr, hτ, not_liftAt fun a => by show V₁.heap a = none; exact V_none a⟩

end EnvOnly

/-! ## A code whose contract is another thread's release -/

namespace Release

open LeanObjectModelTests.OwnApply LeanObjectModelTests.GlobalInv

/-- A code of one argument, a scalar, which it returns: sequentially it
changes nothing; among other threads, another thread may release a
reference to `rC` during it, observed as the other threads' event
(`[.env V' rd']`, `relSpec`'s outcome, which `relSpec` claimed as a
sequential one, `rel_not_legal`). -/
def relSpecI : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r] ∧ IsScalar r ∧ V' = V ∧ rd' = rd
    | .abort => False
  ExecI args V rd io
    | .ok (r, V', rd') => args = [r] ∧ IsScalar r ∧
        (io = ⟨[], none⟩ ∧ V' = V ∧ rd' = rd ∨
          io = ⟨[.env V' rd'], none⟩ ∧ DecRefLive 0x40 V rd (.ok (V', rd')))
    | .abort => False

def relSpecIs : CodeSpecs := fun fn => if fn = 0x1000 then some relSpecI else none

theorem argRefs_box0 (q : Nat) : argRefs [box 0] q = resultRefs (box 0) q := by
  simp only [argRefs, resultRefs, box_isScalar, not_true_eq_false, and_false, ↓reduceIte]
  split
  · rfl
  · rename_i hq
    exact List.count_eq_zero.mpr fun h => hq ((List.mem_singleton.mp h) ▸ box_isScalar 0)

/-- **Legal among other threads**: its sequential execution, no event,
the one among other threads with no other thread's event; the other,
the other threads' event, its end the entry with the event's view and
bytes; both holding nothing, the result a scalar. -/
theorem relLegalI (E : RuntimeEnv A) (V : AllocView) (rd : ByteReader) :
    relSpecI.LegalI E [box 0] V rd := by
  refine ⟨fun obs out hx => ?_, fun io out hx => ?_⟩
  · match out, hx with
    | .ok (r, V', rd'), ⟨e, h1, h2, h3, h4⟩ =>
      subst e; exact ⟨⟨h1, h2, .inl ⟨rfl, h3, h4⟩⟩, trivial, fun _ h => nomatch h⟩
    | .abort, h => exact h.elim
  · match out, hx with
    | .ok (r, V', rd'), hx' =>
      obtain ⟨h1, -, hio⟩ := hx'
      simp only [List.cons.injEq, and_true] at h1
      subst h1
      rcases hio with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩
      · refine ⟨⟨by decide, rfl, _, .nil _, rfl, rfl, funext argRefs_box0, rfl, rfl⟩, ?_⟩
        simp [ICallObs.demand, ICallObs.requests, CallEvent.requests]
      · refine ⟨⟨by decide, rfl, _, .env (.nil _), rfl, rfl, funext argRefs_box0, rfl, rfl⟩, ?_⟩
        simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request]
    | .abort, h => exact h.elim

/-- **The code's contract among other threads at every entry
`apply_oversat` builds from `rs`** (`OverEntry`, of any block size, the
increments of no fixed argument changing nothing): for each of its
executions, `P` of the result at the lifted end of the run, given that
no marking is in progress there and that dropping `rC` there exhausts
nothing. The sequential execution ends at the entry; the other's event
is the other thread's release of its reference to `rC`, a step of theirs
(`OtherStep.releaseLive`: the caller's frame, the callee's and the
other thread each hold one of `rC`'s three references), ending with
`rC` at `-2`. -/
theorem relLifts (E : RuntimeEnv A) {n : Nat} {s₁ : RunState}
    (hOE : OverEntry rs false 0x40 rHdr [] n rV rrd s₁) {P : Nat → RunState → Prop}
    (hP : ∀ τ : RunState, τ.g.CallIdle → (∀ c, ¬ DropExhausts τ.g.V.heap 0x40 c) → P (box 0) τ) :
    ILiftsAt A [(rQ, rhf)] rQ rQ (s₁.calleeHf rhf (argRefs [box 0])) E (s₁.callee (argRefs [box 0])) relSpecI
      [box 0] rV rrd P := by
  obtain ⟨-, K, raw', mt, hK, hraw, rfl⟩ := hOE
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho, rfl⟩ := hK
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  obtain ⟨-, rfl, rfl⟩ := hraw.resolve_right fun ⟨_, h, _⟩ => absurd h (by decide)
  intro _ _ _ hidle _ _ _ _ _
  refine ⟨relLegalI E rV rrd, fun io g V₂ rd₂ hex => ?_⟩
  obtain ⟨hg, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, hrel⟩⟩ := hex
  all_goals simp only [List.cons.injEq, and_true] at hg
  all_goals subst hg
  · exact ⟨hidle, hP _ hidle fun c => no_exhaust (o := rC) rfl (by decide) c⟩
  · obtain ⟨o₂, rc₂, ho₂, hdec₂, o₃, ho₃, hV₂, -, -⟩ := hrel
    rw [rV_at] at ho₂ ho₃
    cases ho₂; cases ho₃
    rw [show decRef rC.1.rc = some (-2) by decide] at hdec₂
    cases hdec₂
    subst hV₂
    intro c p σ' hO hV _ _ _ _
    have hidle' : σ'.g.CallIdle := GState.callIdle_of_filter (by rw [hO.callMarks]; rfl)
    exact ⟨hidle', hP _ hidle' fun c => no_exhaust (by rw [hV]; exact rV₁_at) (by decide) c⟩

/-- **The other thread's release, a step of theirs at that entry**
(`OtherStep.releaseLive`: the caller's frame, the callee's and the
other thread each hold one of `rC`'s three references): the release's
observation takes it (`IEnvSteps`). -/
theorem relEnv {n : Nat} {s₁ : RunState} (hOE : OverEntry rs false 0x40 rHdr [] n rV rrd s₁)
    (hd : Discipline rQ (s₁.calleeHf rhf (argRefs [box 0])) (s₁.callee (argRefs [box 0])))
    (hl : (s₁.callee (argRefs [box 0])).Laid A (s₁.calleeHf rhf (argRefs [box 0])))
    (ht : (s₁.callee (argRefs [box 0])).g.TokensOK) :
    IEnvSteps A [(rQ, rhf)] rQ rQ (s₁.calleeHf rhf (argRefs [box 0])) (s₁.callee (argRefs [box 0]))
      (CallState.entry [box 0] rV rrd) [.env rV₁ rrd₁] := by
  obtain ⟨-, K, raw', mt, hK, hraw, rfl⟩ := hOE
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho, rfl⟩ := hK
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  obtain ⟨-, rfl, rfl⟩ := hraw.resolve_right fun ⟨_, h, _⟩ => absurd h (by decide)
  exact ⟨_, _, _, OtherStep.releaseLive (A := A) hd hl ht (a := 0x40) (o := rC) (rc' := -2)
    (by decide) (GState.not_reserved_nil rfl _) rfl (by decide) (by decide)
    (.inl (by decide)) rrel, rfl, rfl, fun _ _ _ => trivial⟩

/-- **The domain of `lean_apply_2(rC, box 0, box 3)` among other
threads**, every arm discharged: `apply_oversat` keeps the shared `rC`
over the call, the code's contract among other threads holds at every
entry it builds (`relLifts`), and at the lifted end of each of the
code's executions, the sequential one's (`rC` at `-3`) and the
other thread's release's (`-2`), the drop of `rC` after the call has its
domain (`ResumeDropOK`: it exhausts nothing) and the application of the
scalar result to the rest drops a scalar. -/
theorem rDom (E : RuntimeEnv A) : ApplyDom A [] rQ rQ rhf relSpecIs E (fun _ _ => True) 3 rs 0x40 [box 0, box 3] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
  · intro _ w hw; rw [rRefs] at hw; cases hw
  · intro h; cases h
  · intro _ _ _; decide
  intro spec hS n V₀ rd₀ hoc s₁ hOE
  simp only [relSpecIs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨rfl, rfl⟩ : V₀ = rV ∧ rd₀ = rrd := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs] at hoc
    exact ⟨hoc.1.trans (nil_view rV).symm, funext fun x => hoc.2.1 x fun _ _ _ h => absurd rfl h⟩
  refine relLifts E hOE fun τ _ hne => ⟨fun _ _ => ⟨fun c hc => absurd hc (hne c),
    fun b _ _ hb => absurd hb (hne b)⟩, fun V₃ rd₃ _ σ₃ _ => ?_⟩
  rw [iteT (box_isScalar 0)]
  refine ⟨?_, fun _ _ _ _ _ => trivial⟩
  show DecEachDom A rQ rhf σ₃ [box 3]
  simp only [DecEachDom]
  rw [iteT (box_isScalar 3)]
  trivial

/-- **The code's run among other threads from the entry
`apply_oversat` builds**: from `rs`, `OverCall`'s own steps
(`OverCall.composeRun`) reach the entry `OverEntry` names, where the
code's contract among other threads holds (`relLifts`), and the run of
the other thread's release reaches `rC` at `-2`
(`ILiftsAt.codeRunsAt`), the outcome the sequential contract `relSpec`
claimed and could not have (`rel_not_legal`). -/
example (E : RuntimeEnv A) : ∃ s₁ : RunState, OverEntry rs false 0x40 rHdr [] 24 rV rrd s₁ ∧
    ∃ (c p : Nat → Nat) (t : RunState),
      GRun (OwnStepM A [(rQ, rhf)] rQ rQ (s₁.calleeHf rhf (argRefs ([] ++ [box 0, box 3].take 1))))
        (OtherStep A [(rQ, rhf)] rQ (s₁.calleeHf rhf (argRefs ([] ++ [box 0, box 3].take 1)))) c p
        (s₁.callee (argRefs ([] ++ [box 0, box 3].take 1))) t ∧ t.g.V = rV₁ ∧ t.g.rd = rrd₁ := by
  obtain ⟨s₁, hOE, hV, hrd, -, -, -, hmk₁, -, -, -, -, ht₁, -, hdc, hlc, -⟩ :=
    OverCall.composeRun (A := A) (Ψ := []) (Q₀ := rQ) (Q := rQ) (hf := rhf) (k := 1) (args := [box 0, box 3])
      rs rOverCall rfl rdisc (fun _ h => h) (fun _ h h' => absurd h h') rlaid rtoks
      (GState.callIdle_nil rfl)
      (fun q => by
        rw [OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e])
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun _ w hw => by rw [rRefs] at hw; cases hw) (fun h => nomatch h) (fun _ _ _ => by decide)
  have hmk : s₁.g.marks = [] := by rw [hmk₁]; rfl
  obtain ⟨c, p, t, hr, htV, htrd, -⟩ :=
    ((relLifts E hOE (P := fun _ _ => True) fun _ _ _ => trivial).codeRunsAt (fun _ h => h)
      (fun _ h h' => absurd h h')).run
    hdc hlc ht₁ (GState.callIdle_nil hmk) hV hrd rfl (fun _ h => h) trivial ⟨[.env rV₁ rrd₁], none⟩
    (box 0) rV₁ rrd₁ ⟨rfl, box_isScalar 0, .inr ⟨rfl, rrel⟩⟩
    (relEnv hOE hdc hlc ht₁)
  exact ⟨s₁, hOE, c, p, t, hr, htV, htrd⟩

/-- **The end of any lifted run of the release** (`CodeRunsAt`'s second
clause, the form an interleaved application reads): after whichever
other threads' step leaves `rV₁` and `rrd₁` from the entry
`apply_oversat` builds, the callee holds the result's reference and no
marking of its own is in progress. -/
example (E : RuntimeEnv A) : ∃ s₁ : RunState, OverEntry rs false 0x40 rHdr [] 24 rV rrd s₁ ∧
    ∀ (c p : Nat → Nat) (σ' : RunState),
      OtherStep A [(rQ, rhf)] rQ (s₁.calleeHf rhf (argRefs [box 0])) c p (s₁.callee (argRefs [box 0])) σ' →
      σ'.g.V = rV₁ → σ'.g.rd = rrd₁ → σ'.mine = resultRefs (box 0) ∧ σ'.g.CallIdle := by
  obtain ⟨s₁, hOE, hV, hrd, -, -, -, hmk₁, -, -, -, -, ht₁, -, hdc, hlc, -⟩ :=
    OverCall.composeRun (A := A) (Ψ := []) (Q₀ := rQ) (Q := rQ) (hf := rhf) (k := 1) (args := [box 0, box 3])
      rs rOverCall rfl rdisc (fun _ h => h) (fun _ h h' => absurd h h') rlaid rtoks
      (GState.callIdle_nil rfl)
      (fun q => by
        rw [OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e])
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun _ w hw => by rw [rRefs] at hw; cases hw) (fun h => nomatch h) (fun _ _ _ => by decide)
  have hmk : s₁.g.marks = [] := by rw [hmk₁]; rfl
  refine ⟨s₁, hOE, fun c p σ' hO hσV hσrd => ?_⟩
  obtain ⟨-, -, hm, -, hidle, -⟩ :=
    ((relLifts E hOE (P := fun _ _ => True) fun _ _ _ => trivial).codeRunsAt (fun _ h => h)
      (fun _ h h' => absurd h h')) hdc hlc ht₁ (GState.callIdle_nil hmk) hV hrd rfl (fun _ h => h)
      trivial ⟨[.env rV₁ rrd₁], none⟩ (box 0) rV₁ rrd₁ ⟨rfl, box_isScalar 0, .inr ⟨rfl, rrel⟩⟩
      |>.2 σ' (.env hO hσV hσrd (.nil _ _))
  exact ⟨hm, hidle⟩

/-- **At an entry of the same view and bytes where no other thread can
release, the contract holds too**: from `rs`, the call retains `rC` and
the other thread releases its own reference (`rRetainRelease`), so the
callee's frame holds all three of `rC`'s references there. `relSpecI`
still lists the release among its executions (its executions are keyed
by the arguments, view and bytes alone), and the lift asks nothing of
it there: no other threads' step leaves `rC` at `-2` (`r_no_release`),
and the sequential execution ends at the entry. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (t : RunState),
    GRun (OwnStep A [] rQ rhf) (OtherStep A [] rQ rhf) c p rs t ∧ t.g.V = rV ∧ t.g.rd = rrd ∧
      ILiftsAt A [(rQ, rhf)] rQ rQ (t.calleeHf rhf (argRefs [box 0])) E (t.callee (argRefs [box 0])) relSpecI
        [box 0] rV rrd (fun _ _ => True) := by
  obtain ⟨c, p, t, hrun, hV, hrd, hm, -, -⟩ := rRetainRelease
  have h3 : t.calleeHf rhf (argRefs [box 0]) 0x40 = 3 := by
    show rhf 0x40 + (t.mine 0x40 - argRefs [box 0] 0x40) = 3
    rw [hm]; decide
  refine ⟨c, p, t, hrun, hV, hrd, fun hdc _ _ hidle hκV _ _ _ _ =>
    ⟨relLegalI E rV rrd, fun io g V₂ rd₂ hex => ?_⟩⟩
  obtain ⟨-, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, hrel⟩⟩ := hex
  · exact ⟨hidle, trivial⟩
  · obtain ⟨o₂, rc₂, ho₂, hdec₂, o₃, ho₃, hV₂, -, -⟩ := hrel
    rw [rV_at] at ho₂ ho₃
    cases ho₂; cases ho₃
    rw [show decRef rC.1.rc = some (-2) by decide] at hdec₂
    cases hdec₂
    subst hV₂
    intro c' p' σ' hO hσV _ _ _ _
    exact (r_no_release hdc h3 hκV (.env hO (.done _)) (by rw [hσV]; exact rV₁_at) rfl).elim

end Release

/-! ## A rejected event -/

/-- **An other threads' event changing an object the call holds
single-threaded is rejected**: no step of theirs changes it
(`OtherStep.notHeld`), so no observation with that event is one the
other threads' steps take (`IEnvSteps`), at any run state, and the lift
asks nothing after it (`ILifts`). -/
theorem env_notHeld {Q : Nat → Prop} {hf : Nat → Nat} {σ : RunState} {s : CallState} {V' : AllocView}
    {rd' : ByteReader} {evs : List CallEvent} {x : Nat} {o : Obj}
    (hx : σ.g.V.heap x = some o) (hsh : isUnshared o.1.rc = true) (hm : 0 < σ.mine x)
    (hV' : V'.heap x ≠ σ.g.V.heap x) :
    ¬ IEnvSteps A [] Q Q hf σ s (.env V' rd' :: evs) := by
  rintro ⟨c, p, σ', hO, hV, -, -⟩
  have := hO.notHeld x o hx hsh (.inl (by rw [hV]; exact hV'))
  omega

/-- For example, another thread setting the count of `yX` of
`OwnApply.lean` (single-threaded at 3, the call holding two of its
references) while the call runs. -/
example {Q : Nat → Prop} {hf : Nat → Nat} {s : CallState} {rd' : ByteReader}
    {evs : List CallEvent} :
    ¬ IEnvSteps A [] Q Q hf OwnApply.ys s
      (.env { OwnApply.ys.g.V with heap := OwnApply.ys.g.V.heap.setRc 0x40 4 } rd' :: evs) :=
  env_notHeld OwnApply.ys_at (by decide) (by decide) (by decide)

end LeanObjectModelTests.CallLiftI
