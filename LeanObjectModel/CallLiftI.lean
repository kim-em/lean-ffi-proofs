/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallLift
public import LeanObjectModel.OwnNest
public import LeanObjectModel.MarkMtTrack

/-!
# A call's run among other threads as a caller run (milestone 5)

A call's execution among other threads is observed as its operations
and the other threads' changes to the view and bytes between them
(`ICallObs`, `IRun`). This file lifts such a run to a run of the call's
own steps interleaved with the other threads' (`GRun (OwnStepM A Ψ Q₀ Q
hf) (OtherStep A Ψ Q hf)`):

- **What the lift asks of each event** (`ILifts`, trusted, docs/TRUST.md),
  recursive on the events from the actual run state `σ` the call state
  `s` lifts to (`RunState.At`): an operation of the call's, the call's
  own marking idle there and the operation in its domain there
  (`LiftStepOK`, at the objects `Q₀` the call's own steps protect),
  continuing at the lifted next state (`RunState.liftIn`, the global
  token lists as the operation leaves them, `tokNext`) for each record
  of skips the operation may leave (`CallStepSkips`); the other threads'
  change, after every step of theirs (`OtherStep`, at `Q`) from `σ` to a
  state at the event's view and bytes, continuing there (the actual one
  among them; one no step of theirs leaves asks nothing); the call's
  `lean_mark_mt`, after every mark segment from `σ` to a state at its
  view and bytes (`MarkSegment`: the call's start, its busy own steps
  among the other threads' and its finish, or the fast path); the
  call's exchange of a ref on its atomic path (a stuck single-threaded
  receiver included), the exchange's own-step domain (`RefSwapOK`) at
  `σ` and, for a put into a null slot, no get window open on the ref,
  continuing at the lifted next state; each
  continuation asked only of a state of the discipline, laid out, with
  well-formed tokens.
- **The other threads' steps a run takes** (`IEnvSteps`): for each of
  their events, some step of theirs to its view and bytes, and for each
  mark some segment to its view and bytes; none for an observation of
  the call's operations alone (`IEnvSteps.own`).
- **Lifted runs** (`ILiftTrace`): for each operation, a run of the
  call's own steps alone, no other threads' step among them, to its
  lifted next state; for each other threads' event, a step of theirs to
  its view and bytes; for each mark, a segment; for each ref exchange,
  the call's own step (`OwnStepM.refx`, `RefSwapEffect.ownStepPut`); so
  every other threads' step of a lifted run is one its observation
  names, or inside one of its marks (none for an observation of the call's
  operations alone, `ILiftTrace.grun_own`). Under `ILifts`, from a
  state of the discipline at `Q`, laid out, with well-formed tokens,
  every lifted run ends at a state at the run's last call state where
  `Fin` holds (`ILifts.fin`); along the steps `IEnvSteps` names one
  exists (`ILifts.trace`, each operation lifted by `CallStep.liftOwnIn`);
  each is a run of own and other steps (`ILiftTrace.grun`; together
  `ILifts.run`).
  An other threads' step keeps the call's tokens in the lists it found
  them in (`OtherStep.tok_mem`).
- **A mark's segments, read** (`MarkSegment.ret`, `MarkSegment.iRun`):
  a segment, a spilling one included, returns as the contract's mark
  event says; a failing segment (`MarkFailSegment`, its last step the
  `fail` on the call's record, after which the model reads nothing) ends as the
  contract's `markFailed` says (`MarkFailSegment.permitted`).
- **The sequential case** (`LegalRun.iLifts_entry`): a legal run, with
  no other thread's event, meets `ILifts` from the entry's conditions
  (`LiftEntry`), as `LegalRun.liftOwn_entry` lifts it.
- **The generic lift** (`IRun.iLifts`): a run among other threads'
  changes meets `ILifts`, from a state of the discipline, laid out,
  with well-formed tokens, at its first state, the call's marking idle
  when the run has an event other than the other threads', and its raw
  blocks packable when it has an operation; the lift's conditions there
  when it starts with an operation (`LiftAt`, trusted, `LiftEntry`'s at
  any state at the call's); and what `IRestarts` (trusted) asks after
  each other threads' change and each mark (`LiftAt` where an
  operation follows), at each ref exchange (the part of its domain the
  contract does not give) and at the end: along the call's operations the conditions carried as in the
  sequential case, each operation's domain derived from them
  (`LiftStepOK.of_entry`); after an other threads' change restarted at
  the state their step leaves, its own anchor with no skip
  (`RunState.At.eq_liftIn`), its global invariant from the discipline,
  the layout and the tokens (`CallGlobal.of_at`), its ledger premise
  from the discipline there (`Discipline.callReads_of_at`, given only
  the globals' roots).
- **At a run index `P`** (SC-2P): each theorem above holds at every `P`,
  the other threads' steps `OtherStepP` at `P` (which may write a shared
  object of `Q ∩ P`, `SharedWrite`) and the states `DisciplineP Q P`
  (`IRun.iLiftsP`, `ILiftsP.fin`, `ILiftsP.trace`, `ILiftsP.run`,
  `ILiftTraceP.grun`, `MarkSegmentP.ret`, `MarkFailSegmentP.permitted`;
  the names at `⊥` their instances); the sequential case stays at
  `P = ⊥`. `IRun.runMutP` composes the lift with the run frame
  (`GRun.callMutP_lent`): along the other threads' steps a run takes, it
  lifts to a run on which each object of `Q \ Q₀` the call borrows is
  related by a `LentRun`, in `P` or not (an object-level relation: the
  other threads' write of a shared lent object, `SharedWrite`, is an
  `InPlaceStep` of it, `SharedWrite.inPlaceStep`, so its `SharedRun` is a
  `LentRun`, `SharedRun.lentRun`; not that the call holds the authority
  to make that write), and each object
  of `Q₀ ∩ P` by a `SharedRun`, the other threads' writes of it admitted;
  `ILiftTraceP.frameMut` frames a selected lifted run alike.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## Other threads' steps keep the call's tokens -/

/-- An other threads' step keeps the global token lists, or is an
allocator step. -/
theorem EnvStepP.lists {P : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepP A Ψ Q P hf c p s s') :
    (s'.raw = s.raw ∧ s'.resv = s.resv) ∨ AllocStep A c p s s' := by
  cases h with
  | prim h => exact .inl h.store
  | stale h => exact .inl h.store
  | mark _ _ _ _ _ _ hraw hresv => exact .inl ⟨hraw, hresv⟩
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hraw hresv => exact .inl ⟨hraw, hresv⟩
  | write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hraw hresv => exact .inl ⟨hraw, hresv⟩
  | del _ hraw hresv => exact .inl ⟨hraw, hresv⟩
  | alloc h => exact .inr h
  | slot _ _ _ _ _ _ _ _ _ _ _ _ _ hraw hresv => exact .inl ⟨hraw, hresv⟩
  | walk hw => exact .inl ⟨hw.kept.2.2.1, hw.kept.2.2.2⟩
  | update hu => exact .inl ⟨hu.raw, hu.resv⟩
  | pending h => exact .inl h.lists
  | cleanup hc =>
    rcases hc.kinds with hp | ⟨-, hr, hv⟩ | ⟨-, e⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, hv, -⟩
    · exact .inl hp.store
    · exact .inl ⟨hr, hv⟩
    · exact .inl ⟨by rw [e], by rw [e]⟩
    · exact .inl ⟨hr, hv⟩

/-- `EnvStep.lists` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.lists {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') :
    (s'.raw = s.raw ∧ s'.resv = s.resv) ∨ AllocStep A c p s s' :=
  EnvStepP.lists (P := fun _ => False) h

/-- An allocator step keeping a token's count in the token lists keeps
it in the list it was in. -/
theorem AllocStep.tok_mem {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s')
    {b : Nat × Nat} (hc : (s'.raw ++ s'.resv).count b = (s.raw ++ s.resv).count b) :
    (b ∈ s.raw → b ∈ s'.raw) ∧ (b ∈ s.resv → b ∈ s'.resv) := by
  cases h with
  | alloc _ _ _ _ _ _ _ _ _ hr hv => rw [hr, hv]; exact ⟨List.mem_cons_of_mem _, id⟩
  | reserve _ _ _ _ _ _ _ _ hr hv => rw [hr, hv]; exact ⟨id, List.mem_cons_of_mem _⟩
  | init _ _ _ _ _ _ _ _ _ _ hr hv => rw [hr, hv]; exact ⟨id, id⟩
  | @adopt _ _ x o _ _ _ _ _ _ _ _ _ _ _ _ hr hv =>
    rw [hr, hv] at hc ⊢
    refine ⟨fun hb => (List.mem_erase_of_ne fun e => ?_).mpr hb, id⟩
    subst e
    rw [List.count_append, List.count_append, List.count_erase_self] at hc
    have := List.count_pos_iff.mpr hb; omega
  | @free _ _ x n _ _ _ _ _ _ _ _ hr hv =>
    rw [hr, hv] at hc ⊢
    have hne : b ∈ s.raw ++ s.resv → b ≠ (x, n) := fun hb e => by
      subst e
      have := List.count_pos_iff.mpr hb
      rw [List.count_append, List.count_append, List.count_erase_self, List.count_erase_self] at hc
      rw [List.count_append] at this
      omega
    refine ⟨fun hb => (List.mem_erase_of_ne (hne (List.mem_append_left _ hb))).mpr hb,
      fun hb => (List.mem_erase_of_ne (hne (List.mem_append_right _ hb))).mpr hb⟩
  | retire _ _ _ _ _ _ _ _ _ _ _ _ hr hv => rw [hr, hv]; exact ⟨List.mem_cons_of_mem _, id⟩

/-- **An other threads' step keeps each of the call's tokens in the
global list it was in** (`OtherStep.tokens`: its count kept).
At a general run index `P`; `OtherStep.tok_mem` is its instance at `P = ⊥`. -/
theorem OtherStepP.tok_mem {Pw : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {σ σ' : RunState}
    (h : OtherStepP A Ψ Q Pw hf c p σ σ') {b : Nat × Nat} (hb : σ.mineTok b) :
    (b ∈ σ.g.raw → b ∈ σ'.g.raw) ∧ (b ∈ σ.g.resv → b ∈ σ'.g.resv) := by
  rcases h.step.lists with ⟨hr, hv⟩ | ha
  · rw [hr, hv]; exact ⟨id, id⟩
  · exact ha.tok_mem (h.tokens b (.inl hb)).1

/-- **An other threads' step keeps each of the call's tokens in the
global list it was in** (`OtherStep.tokens`: its count kept). -/
theorem OtherStep.tok_mem {Q : Nat → Prop} {hf c p : Nat → Nat} {σ σ' : RunState}
    (h : OtherStep A Ψ Q hf c p σ σ') {b : Nat × Nat} (hb : σ.mineTok b) :
    (b ∈ σ.g.raw → b ∈ σ'.g.raw) ∧ (b ∈ σ.g.resv → b ∈ σ'.g.resv) :=
  OtherStepP.tok_mem h hb

/-! ## A run state at a call state -/

/-- **The run state `σ` is at the call state `s`**: at its view and
bytes, the call holding its references and its tokens, each in the
global list of its kind, with no duplicate. -/
structure RunState.At (σ : RunState) (s : CallState) : Prop where
  view : σ.g.V = s.view
  bytes : σ.g.rd = s.bytes
  mine : σ.mine = s.held
  mineTok : ∀ b, σ.mineTok b ↔ b ∈ s.raw ++ s.resv
  raw : ∀ b ∈ s.raw, b ∈ σ.g.raw
  resv : ∀ b ∈ s.resv, b ∈ σ.g.resv
  nodup : (s.raw ++ s.resv).Nodup

/-- A run state at `s` is its own lift at `s`, with its token lists and
no skip. -/
theorem RunState.At.eq_liftIn {σ : RunState} {s : CallState} (h : σ.At s)
    (hle : ∀ q, σ.mine q ≤ σ.g.held q) : σ.liftIn [] s σ.g.raw σ.g.resv = σ :=
  (RunState.eq_lift (κ := σ) (K := []) h.view h.bytes
    (fun q => by have := hle q; rw [h.mine] at this ⊢; omega) (List.append_nil _).symm rfl rfl
    rfl rfl rfl rfl (fun q => by rw [h.mine]) h.mineTok rfl rfl).symm

/-- A call's entry state lifts to the run state it is entered at. -/
theorem RunState.at_entry {κ : RunState} {xs : List Nat} (hm : κ.mine = argRefs xs)
    (hmt : ∀ b, ¬ κ.mineTok b) : κ.At (CallState.entry xs κ.g.V κ.g.rd) :=
  ⟨rfl, rfl, hm, fun b => by simp [CallState.entry, hmt b],
    fun _ h => by simp [CallState.entry] at h, fun _ h => by simp [CallState.entry] at h,
    by simp [CallState.entry]⟩

/-- An operation's tokens are among the global lists it leaves. -/
theorem tokNext_mem {r r' R : List (Nat × Nat)} (hr : ∀ b ∈ r, b ∈ R) {b : Nat × Nat}
    (hb : b ∈ r') : b ∈ tokNext r r' R := by
  unfold tokNext
  by_cases h : b ∈ r
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hr b h, by simp [hb]⟩)
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [h]⟩)

/-- An operation leaves the call's tokens without duplicates: a new one
is fresh. -/
theorem CallStep.nodup_next {E : RuntimeEnv A} {G : Nat → Prop} {κ : RunState}
    {K : List InFlight} {s t : CallState} {R Rv : List (Nat × Nat)} (h : CallStep E G s t)
    (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv) (hrv : (s.raw ++ s.resv).Nodup)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) : (t.raw ++ t.resv).Nodup := by
  have hin : ∀ b, b ∈ s.raw ++ s.resv → b ∈ R ++ Rv := fun b hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ (hR _ hm)
    · exact List.mem_append_right _ (hRv _ hm)
  cases h with
  | alloc _ _ _ hA =>
    have hfr := lift_fresh ht hA.1 hA.2.2.2.1
    rw [List.cons_append]
    exact List.nodup_cons.mpr ⟨fun hm => hfr (hin _ hm), hrv⟩
  | reserve hRes =>
    have hfr := lift_fresh ht hRes.1 hRes.2.2.2.1
    exact List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hm => hfr (hin _ hm), hrv⟩)
  | publish => exact (List.erase_sublist.append (List.Sublist.refl _)).nodup hrv
  | freeRaw => exact (List.erase_sublist.append (List.Sublist.refl _)).nodup hrv
  | freeReserved => exact ((List.Sublist.refl _).append List.erase_sublist).nodup hrv
  | retain | drop | init | write | free => exact hrv

/-- A run state at `s` lifted to an operation's next state `t` is at
`t`. -/
theorem RunState.At.liftIn_next {σ : RunState} {s t : CallState} {K₂ : List InFlight}
    (h : σ.At s) (hnd : (t.raw ++ t.resv).Nodup) :
    (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).At t :=
  ⟨rfl, rfl, rfl, fun _ => Iff.rfl, fun _ hb => tokNext_mem h.raw hb,
    fun _ hb => tokNext_mem h.resv hb, hnd⟩

/-- A lift of a lift is a lift. -/
theorem RunState.liftIn_liftIn (κ : RunState) (K K₂ : List InFlight) (s t : CallState)
    (R Rv R' Rv' : List (Nat × Nat)) :
    (κ.liftIn K s R Rv).liftIn K₂ t R' Rv' = κ.liftIn (K ++ K₂) t R' Rv' := by
  simp only [RunState.liftIn, List.append_assoc, Nat.add_sub_cancel]

/-! ## The call's own `lean_mark_mt` among other threads -/

/-- Another thread's step keeps the call marking.
At a general run index `P`; `OtherStep.busy` is its instance at `P = ⊥`. -/
theorem OtherStepP.busy {Pw : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hb : ¬ s.g.CallIdle) : ¬ s'.g.CallIdle := fun hi =>
  hb (GState.callIdle_of_filter (by
    rw [← h.callMarks]; exact List.filter_eq_nil_iff.mpr fun r hr => by simp [hi r hr]))

/-- Another thread's step keeps the call marking. -/
theorem OtherStep.busy {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hb : ¬ s.g.CallIdle) : ¬ s'.g.CallIdle :=
  OtherStepP.busy h hb

/-- A step of a split marking keeps the global token lists. -/
theorem MarkSplit.lists {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    s'.raw = s.raw ∧ s'.resv = s.resv := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ hr hv => exact ⟨hr, hv⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ hr hv => exact ⟨hr, hv⟩
  | fail _ _ _ _ _ _ _ _ _ _ _ _ _ hr hv => exact ⟨hr, hv⟩
  | finish _ _ _ _ _ _ _ _ _ _ hr hv => exact ⟨hr, hv⟩

/-- **The call's own step from or to a busy marking is a walk step**
(`OwnStepM.walk`): every other arm keeps the call idle. It keeps the
call's references and tokens and the global token lists, it is a split
marking's step checked against the own steps' `Q` (SC-2), and it is a
step for any set `Qm` of the discipline. -/
theorem OwnStepM.busy {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hb : ¬ s.g.CallIdle ∨ ¬ s'.g.CallIdle) :
    (s'.mine = s.mine ∧ s'.mineTok = s.mineTok ∧ s'.g.raw = s.g.raw ∧ s'.g.resv = s.g.resv) ∧
      (∀ Qm', OwnStepM A Ψ Q Qm' hf c p s s') ∧ MarkSplit A Q s.g s'.g := by
  have hk : s'.g.marks = s.g.marks → s.g.CallIdle → False := fun hm hi =>
    hb.elim (fun h => h hi) fun h => h (fun r hr => hi r (hm ▸ hr))
  cases h with
  | prim step => exact (hk step.marks ‹s.g.CallIdle›).elim
  | alloc => exact (hk ‹s'.g.marks = s.g.marks› ‹s.g.CallIdle›).elim
  | update step => exact (hk step.marks ‹s.g.CallIdle›).elim
  | thunk => exact (hk ‹s'.g.marks = s.g.marks› ‹s.g.CallIdle›).elim
  | refx h => exact (hk h.marks h.idle).elim
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact ⟨⟨mine, mineTok, step.lists⟩, fun _ => .walk step others calls one mine mineTok hfTok c0 p0,
      step⟩

/-- **A busy own step is a walk step**: an own step from or to a state
with a record of the call's is `OwnStepM.walk`'s (every other own step
keeps the markings, from an idle state). -/
theorem OwnStepM.walk_of_busy {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hb : ¬ s.g.CallIdle ∨ ¬ s'.g.CallIdle) :
    OwnWalk A Q hf c p s s' := by
  have hk : s'.g.marks = s.g.marks → s.g.CallIdle → False := fun hm hi =>
    hb.elim (fun h => h hi) fun h => h (fun r hr => hi r (hm ▸ hr))
  cases h with
  | prim step => exact (hk step.marks ‹s.g.CallIdle›).elim
  | alloc => exact (hk ‹s'.g.marks = s.g.marks› ‹s.g.CallIdle›).elim
  | update step => exact (hk step.marks ‹s.g.CallIdle›).elim
  | thunk => exact (hk ‹s'.g.marks = s.g.marks› ‹s.g.CallIdle›).elim
  | refx h => exact (hk h.marks h.idle).elim
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact ⟨step, others, calls, one, mine, mineTok, hfTok, c0, p0⟩

/-- **The call's own `lean_mark_mt(w)` among other threads, from an idle
state `σ` to an idle state `τ`** (trusted, docs/TRUST.md, the domain of
`ILifts`'s mark event): at once, `τ = σ`, on a scalar or a root not
`is_unshared` (object.cpp:685), a machine word (`w < addrSpace`, as a
`lean_object *` is; a walk's root is an object's address); otherwise the call's own step starting
its record (`MarkSplit.start`, the call busy after it), rooted at `w`;
the walk's iterations among other threads' steps, the call taking only
steps that leave it busy (it does nothing else while it marks); and its
own step after which it is idle again (the finish). The record's
worklist growth requests when it finishes are `reqs` (`Marking.reqs`,
granted: a walk whose worklist spills is one; none on the fast path,
`reqs = []` there). A walk whose growth request fails has no segment but
a failing one (`MarkFailSegment`). The call's own steps are its walk's
(`OwnStepM.busy`), whose reservations are checked against the own
steps' `Q₀` (`OwnStepM.walk`'s `MarkSplit A Q₀`, SC-2): a walk that
would mark (reserve) an object of `Q₀` has no segment, while one of
`Q \ Q₀`, lent to the call, it may mark (`LentMark`) (an object of
`Q₀` the walk skips, its
count not `is_unshared`, does not matter, nor does any on the fast
path). A walk's start parks a reference to the root
(`MarkSplit.start`'s `parked`, at most the call's and its frame's), which
the contract's mark event holds (`IRun.mark`: every runtime caller marks
an owned object). The segment spans
the walk exactly, as the mark event does (`CallEvent.mark`): other
threads' steps before its start or after its finish, and around a mark
that returns at once, are `env` events of their own. At a write permission `P` (SC-2): the other threads' steps inside the segment are `OtherStepP` at `P`, and its own steps `OwnStepM A Ψ Q₀ Q`, their walk checking `Q₀`; `MarkSegment` is the instance at `P = ⊥`. -/
def MarkSegmentP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (w : Nat)
    (reqs : List Nat) (σ τ : RunState) : Prop :=
  σ.g.CallIdle ∧ τ.g.CallIdle ∧
    (((IsScalar w ∨ ∃ o, σ.g.V.heap w = some o ∧ isUnshared o.1.rc = false) ∧ w < addrSpace ∧
        τ = σ ∧ reqs = []) ∨
      ∃ (c₀ p₀ c p c₁ p₁ : Nat → Nat) (s₀ s₁ : RunState),
        OwnStepM A Ψ Q₀ Q hf c₀ p₀ σ s₀ ∧ ¬ s₀.g.CallIdle ∧
        (∃ r ∈ s₀.g.marks, r.byCall = true ∧ r.root = w) ∧
        GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q P hf)
          c p s₀ s₁ ∧
        OwnStepM A Ψ Q₀ Q hf c₁ p₁ s₁ τ ∧
        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)

/-- `MarkSegmentP` with no slot of an object of `Q` written by the other threads (`P = ⊥`). -/
abbrev MarkSegment (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (w : Nat)
    (reqs : List Nat) (σ τ : RunState) : Prop :=
  MarkSegmentP A Ψ Q₀ Q (fun _ => False) hf w reqs σ τ

/-- **The mark domain** (trusted, docs/TRUST.md, S2): the call's
`lean_mark_mt(w)` at the heap `H` reserves nothing of the own steps'
protected set `Q₀`: `w` is a tagged scalar, or every object of its
unshared `MarkSet` is outside `Q₀` (a shared root's `MarkSet` is empty).
The walk's start reserves the whole `MarkSet` (`MarkSplit.start`), and
the call's own steps check it against `Q₀` (`OwnStepM.walk`), so a mark
outside the domain has no segment (`MarkSegmentP.markDom`): `ILiftsP`'s
and `IRestartsP`'s mark clauses ask it, as their ref exchange clauses
ask the ref outside `Q₀`. -/
def MarkDom (Q₀ : Nat → Prop) (H : LeanHeap) (w : Nat) : Prop :=
  IsScalar w ∨ ∀ M, MarkSet isUnshared H w M → ∀ x ∈ M, ¬ Q₀ x

/-- **The call's own `lean_mark_mt(w)` among other threads failing at a
worklist growth request, from an idle state `σ` to the state `g` of the
failure** (trusted, docs/TRUST.md, the domain of a lift's `markFailed`
end): `MarkSegment`'s walk, its start and its iterations among other
threads' steps, the call taking only steps that leave it busy, and then
the split step (`MarkSplit`, at the call's `Q`) after which the call's
record is failed (`Marking.failed`) with the requests `prior ++ [n]`:
the `fail` arm on the call's record (no other step fails a record of
the call), whose iteration's pushes make the walk's `prior.length + 1`-th
growth request, of `n` bytes, after the granted `prior`, and `new[]`
throws `std::bad_alloc` (`lean_mark_mt`'s loop, object.cpp:687-745;
`buffer::set_capacity`'s `new char[]`, buffer.h:39, through `expand`,
before the push). The failure is not one of the call's own steps
(`OwnStepM.walk` asks the call's records unfailed, and the discipline
keeps them so), and nothing follows it under the uncaught premise (`MarkResult.uncaught`): no frame of a
compiled program's runtime (`src/runtime`) catches `std::bad_alloc`, so
the C++ runtime ends the process (`std::terminate`, the unwinder finding
no handler) and the model reads no state after the failure. The `lean`
executable itself catches it (`src/util/shell.cpp:358`, around
`run_shell_main`, exiting with status 1 after finalization, other
threads running meanwhile); that program is outside the premise (`g` is the failure's, the call's
record in it failed and its marking not idle; the contract's end is at
its view and bytes, `ICallEnd.markFailed`). At a write permission `P` (SC-2), as `MarkSegmentP`; the failing split step checks `Q₀`; `MarkFailSegment` is the instance at `P = ⊥`. -/
def MarkFailSegmentP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (w : Nat)
    (prior : List Nat) (n : Nat) (σ : RunState) (g : GState) : Prop :=
  σ.g.CallIdle ∧
    ∃ (c₀ p₀ c p : Nat → Nat) (s₀ s₁ : RunState),
      OwnStepM A Ψ Q₀ Q hf c₀ p₀ σ s₀ ∧ ¬ s₀.g.CallIdle ∧
      (∃ r ∈ s₀.g.marks, r.byCall = true ∧ r.root = w) ∧
      GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q P hf)
        c p s₀ s₁ ∧
      MarkSplit A Q₀ s₁.g g ∧
      ∃ r ∈ g.marks, r.byCall = true ∧ r.failed = true ∧ r.reqs = prior ++ [n]

/-- `MarkFailSegmentP` with no slot of an object of `Q` written by the other threads (`P = ⊥`). -/
abbrev MarkFailSegment (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (w : Nat)
    (prior : List Nat) (n : Nat) (σ : RunState) (g : GState) : Prop :=
  MarkFailSegmentP A Ψ Q₀ Q (fun _ => False) hf w prior n σ g

/-- A run of steps that leave the call busy, from a busy state, ends
busy. -/
theorem GRun.busy_end {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c p s s') (hb : ¬ s.g.CallIdle) : ¬ s'.g.CallIdle := by
  induction h with
  | done => exact hb
  | own hs _ ih => exact ih hs.2
  | env hs _ ih => exact ih (hs.busy hb)

/-- A busy run stays busy, at the write permission `Pw`
(`GRun.busy_end`'s argument: the other threads' steps keep the call's
records, `OtherStepP.callMarks`). -/
theorem GRun.busy_endP {Pw Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q Pw hf)
      c p s s') (hb : ¬ s.g.CallIdle) : ¬ s'.g.CallIdle := by
  induction h with
  | done => exact hb
  | own hs _ ih => exact ih hs.2
  | env hs _ ih =>
    exact ih fun hi => hb (GState.callIdle_of_filter (by
      rw [← hs.callMarks]; exact List.filter_eq_nil_iff.mpr fun r hr => by simp [hi r hr]))

/-- The steps of a busy run are the call's own steps for any discipline's
set beside their own (a walk's step checks only the own steps' set).
At a general run index `P`; `GRun.busy_any` is its instance at `P = ⊥`. -/
theorem GRun.busy_anyP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState} (Qm : Nat → Prop)
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q Pw hf)
      c p s s') :
    GRun (fun c p a b => OwnStepM A Ψ Q₀ Qm hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q Pw hf)
      c p s s' :=
  h.mono (fun _ _ _ _ h => ⟨(h.1.busy (.inr h.2)).2.1 Qm, h.2⟩) fun _ _ _ _ h => h

/-- The steps of a busy run are the call's own steps for any discipline's
set beside their own (a walk's step checks only the own steps' set). -/
theorem GRun.busy_any {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState} (Qm : Nat → Prop)
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c p s s') :
    GRun (fun c p a b => OwnStepM A Ψ Q₀ Qm hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c p s s' :=
  GRun.busy_anyP Qm h

/-- A busy run keeps the call's references and tokens, each of its
tokens in the global list it was in.
At a general run index `P`; `GRun.busy_keeps` is its instance at `P = ⊥`. -/
theorem GRun.busy_keepsP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStepP A Ψ Q Pw hf)
      c p s s') :
    s'.mine = s.mine ∧ s'.mineTok = s.mineTok ∧
      ∀ b, s.mineTok b → (b ∈ s.g.raw → b ∈ s'.g.raw) ∧ (b ∈ s.g.resv → b ∈ s'.g.resv) := by
  induction h with
  | done => exact ⟨rfl, rfl, fun _ _ => ⟨id, id⟩⟩
  | own hs _ ih =>
    obtain ⟨⟨hm, ht, hr, hv⟩, -⟩ := hs.1.busy (.inr hs.2)
    obtain ⟨hm', ht', hk⟩ := ih
    refine ⟨hm'.trans hm, ht'.trans ht, fun b hb => ?_⟩
    rw [← hr, ← hv]; exact hk b (by rw [ht]; exact hb)
  | env hs _ ih =>
    obtain ⟨hm', ht', hk⟩ := ih
    refine ⟨hm'.trans hs.mine_eq, ht'.trans hs.mineTok_eq, fun b hb => ?_⟩
    have h1 := hs.tok_mem hb
    have h2 := hk b (by rw [hs.mineTok_eq]; exact hb)
    exact ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩

/-- A busy run keeps the call's references and tokens, each of its
tokens in the global list it was in. -/
theorem GRun.busy_keeps {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c p s s') :
    s'.mine = s.mine ∧ s'.mineTok = s.mineTok ∧
      ∀ b, s.mineTok b → (b ∈ s.g.raw → b ∈ s'.g.raw) ∧ (b ∈ s.g.resv → b ∈ s'.g.resv) :=
  GRun.busy_keepsP h

/-- **A mark segment is a run of the call's own steps and the other
threads'**. At a general run index `P`; `MarkSegment.grun` is its instance at `P = ⊥`. -/
theorem MarkSegmentP.grun {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat} {σ τ : RunState}
    (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ τ := by
  obtain ⟨-, -, ⟨-, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, hst, -, -, hrun, hfin, -⟩⟩ := h
  · exact ⟨_, _, .done _⟩
  · exact ⟨_, _, .own hst ((hrun.mono (fun _ _ _ _ h => h.1) fun _ _ _ _ h => h).append
      (.own hfin (.done _)))⟩

/-- **A mark segment is a run of the call's own steps and the other
threads'**. -/
theorem MarkSegment.grun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat} {σ τ : RunState}
    (h : MarkSegment A Ψ Q₀ Q hf w reqs σ τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ τ :=
  MarkSegmentP.grun h

/-- **A mark segment keeps the call's references and tokens**, each
token in the global list it was in: its own steps are walk steps
(`OwnStepM.busy`), the other threads' keep them (`OtherStep.mine_eq`,
`OtherStep.tok_mem`). So a state at `s` is at `s` with the view and
bytes the segment leaves.
At a general run index `P`; `MarkSegment.at` is its instance at `P = ⊥`. -/
theorem MarkSegmentP.at {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat} {σ τ : RunState}
    {s : CallState} {V : AllocView} {rd : ByteReader} (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ)
    (hA : σ.At s) (hV : τ.g.V = V) (hrd : τ.g.rd = rd) : τ.At (s.withView V rd) := by
  obtain ⟨-, -, ⟨-, -, rfl, -⟩ | ⟨_, _, _, _, _, _, s₀, s₁, hst, hb₀, -, hrun, hfin, -⟩⟩ := h
  · exact ⟨hV, hrd, hA.mine, hA.mineTok, hA.raw, hA.resv, hA.nodup⟩
  obtain ⟨⟨m0, t0, r0, v0⟩, -⟩ := hst.busy (.inr hb₀)
  obtain ⟨m1, t1, k1⟩ := hrun.busy_keepsP
  obtain ⟨⟨m2, t2, r2, v2⟩, -⟩ := hfin.busy (.inl (hrun.busy_endP hb₀))
  have hmt : τ.mineTok = σ.mineTok := t2.trans (t1.trans t0)
  refine ⟨hV, hrd, by rw [m2, m1, m0]; exact hA.mine, fun b => by rw [hmt]; exact hA.mineTok b,
    fun b hb => ?_, fun b hb => ?_, hA.nodup⟩
  · have hm : s₀.mineTok b := by rw [t0]; exact (hA.mineTok b).mpr (List.mem_append_left _ hb)
    rw [r2]; exact (k1 b hm).1 (by rw [r0]; exact hA.raw b hb)
  · have hm : s₀.mineTok b := by rw [t0]; exact (hA.mineTok b).mpr (List.mem_append_right _ hb)
    rw [v2]; exact (k1 b hm).2 (by rw [v0]; exact hA.resv b hb)

/-- **A mark segment keeps the call's references and tokens**, each
token in the global list it was in: its own steps are walk steps
(`OwnStepM.busy`), the other threads' keep them (`OtherStep.mine_eq`,
`OtherStep.tok_mem`). So a state at `s` is at `s` with the view and
bytes the segment leaves. -/
theorem MarkSegment.at {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat} {σ τ : RunState}
    {s : CallState} {V : AllocView} {rd : ByteReader} (h : MarkSegment A Ψ Q₀ Q hf w reqs σ τ)
    (hA : σ.At s) (hV : τ.g.V = V) (hrd : τ.g.rd = rd) : τ.At (s.withView V rd) :=
  MarkSegmentP.at h hA hV hrd

/-- The root of every object a traversal reaches is live, its count the
traversal's predicate's. -/
theorem MarkReach.root_live {P : Int → Bool} {H : LeanHeap} {r c : Nat} (h : MarkReach P H r c) :
    ∃ o, H r = some o ∧ P o.1.rc = true := by
  induction h with
  | root ho hp => exact ⟨_, ho, hp⟩
  | child _ _ _ _ _ ih => exact ih

/-- **The call's own start of a walk reserves nothing of `Q₀`**: an own
step from an idle state to one that is not is `MarkSplit.start` at the
own steps' `Q₀` (`OwnStepM.walk`), so the call's record's root is a
scalar or every object of its `MarkSet` at the step's heap is outside
`Q₀`. -/
theorem OwnStepM.start_markDom {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) {w : Nat} (hw : ∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) :
    ∀ M, MarkSet isUnshared s.g.V.heap w M → ∀ x ∈ M, ¬ Q₀ x := by
  rcases h.facts_or hinv with hF | hwk
  · exact absurd (by intro r hr; rw [hF.marks] at hr; exact hidle r hr) hb
  have hnil := GState.callIdle_iff.mp hidle
  obtain ⟨r, hr, hbc, hrw⟩ := hw
  have hstep := hwk.step
  cases hstep with
  | @start w₁ o₁ M₁ parked b _ _ _ hM₁ _ hP _ _ _ _ _ _ _ _ hmk =>
    have hr0 : r = ⟨w₁, M₁, [w₁], markWorklistInline, [], [], false, parked, b, none⟩ := by
      have : r ∈ s'.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hbc⟩
      rw [hmk, List.filter_append, hnil] at this
      simp only [List.nil_append, List.mem_filter, List.mem_singleton] at this
      exact this.1
    subst hr0
    subst hrw
    intro M hM x hx
    exact (hP x ((hM₁.mem_iff hM x).mpr hx)).1
  | @step i ri t x rest S hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    exfalso; apply hb
    have hri : ri.byCall = false := hidle ri (List.mem_of_getElem? hi)
    rw [GState.callIdle_iff, hmk, List.filter_set_of_false (p := fun r : Marking => r.byCall) hi ?_ hri,
      hnil]
    exact hri
  | @fail i ri t x rest S k hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    exfalso; apply hb
    have hri : ri.byCall = false := hidle ri (List.mem_of_getElem? hi)
    rw [GState.callIdle_iff, hmk, List.filter_set_of_false (p := fun r : Marking => r.byCall) hi ?_ hri,
      hnil]
    exact hri
  | @finish i ri hi _ _ _ _ _ _ _ _ _ _ _ hmk _ _ =>
    exfalso
    have := hwk.erased_byCall hi hmk
    rw [hidle ri (List.mem_of_getElem? hi)] at this; cases this

/-- **A mark segment's walk marks nothing of `Q₀`** (S2, the mark
domain): from a state whose global invariant holds, a segment of the
call's `lean_mark_mt(w)` (`MarkSegmentP`, at any write permission)
exists only when `w` is a scalar or every object of its `MarkSet` is
outside the own steps' `Q₀`. On the fast path the root is a scalar or
shared, so its `MarkSet` is empty; otherwise the segment's first step is
the walk's start (`OwnStepM.start_markDom`). So `ILiftsP`'s and
`IRestartsP`'s mark domain (`MarkDom`) excludes only marks no segment,
hence no lifted run (`ILiftTraceP.mark`) and no `IEnvStepsP`, passes. -/
theorem MarkSegmentP.markDom {Q₀ Q P : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat}
    {σ τ : RunState} (h : MarkSegmentP A Ψ Q₀ Q P hf w reqs σ τ) (hinv : σ.g.Inv) :
    MarkDom Q₀ σ.g.V.heap w := by
  obtain ⟨hidle, -, ⟨hfast, -, -, -⟩ | ⟨_, _, _, _, _, _, s₀, _, hst, hb₀, hw, -, -, -⟩⟩ := h
  · rcases hfast with hs | ⟨o, ho, hu⟩
    · exact .inl hs
    · refine .inr fun M hM x hx => ?_
      obtain ⟨o', ho', hu'⟩ := (hM.sound x hx).root_live
      rw [ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'
  · exact .inr (hst.start_markDom hinv hidle hb₀ hw)

/-- **A mark segment returns as the contract's mark event says**
(`IRun.mark`'s `MarkRet`), from a laid-out state of the discipline: on
the fast path the walk's one iteration skips the root (a scalar, which no
object is at, or a root whose count is not `is_unshared`), changing
nothing; otherwise the call's record, from the start's heap and bytes,
takes the sequential walk's iterations from its root among the other
threads' steps (`MarkMtCall.Track`: the objects it marks reserved, the
fields outside them allocated and shared, the bytes it does not write
kept), and its finish is the walk's return, its requests the segment's.
The layout is needed: in a heap not laid out, another thread's object
could overlap the unused capacity of one the call reserves, and its
marking write the call's object's bytes.
At a general run index `P`; `MarkSegment.ret` is its instance at `P = ⊥`. -/
theorem MarkSegmentP.ret {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat} {σ τ : RunState}
    (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (hsc : ∀ a, IsScalar a → σ.g.V.heap a = none) :
    w < addrSpace ∧
    ((IsScalar w ∨ ∃ o, σ.g.V.heap w = some o ∧ isUnshared o.1.rc = false) →
      τ.g.V = σ.g.V ∧ τ.g.rd = σ.g.rd) ∧
    MarkRet σ.g.V.heap σ.g.rd w reqs τ.g.V.heap τ.g.rd := by
  obtain ⟨hidle, hidle₂, ⟨hfast, haddr, he, hreqs⟩ | ⟨_, _, _, _, _, _, s₀, s₁, hst, hb₀, ⟨r', hr', hbc', hw'⟩,
    hrun, hfin, hrq⟩⟩ := h
  · subst he hreqs
    exact ⟨haddr, fun _ => ⟨rfl, rfl⟩, { MarkWalk.start _ w with todo := [] },
      .step (.skip rfl hfast) (.refl _), rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
      fun _ h => nomatch h⟩
  obtain ⟨w₀, M, hT₀, ⟨r₀, hr₀, hb₀', hw₀⟩, o₀, ho₀, hu₀⟩ := hst.markMtTrack_startP' hQ₀ hM hd hidle hb₀
  have hw : w₀ = w := by
    obtain ⟨r, hc, hwr, -⟩ := hT₀.1
    have hm : r' ∈ s₀.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr', hbc'⟩
    rw [hc, List.mem_singleton] at hm
    rw [← hwr, ← hw', hm]
  subst hw
  obtain ⟨hd₁, hl₁, hT₁⟩ := hrun.markMtTrackMP hQ₀ hM (hst.discipline_mut hQ₀ hM hd).2.1 (OwnStepM.laidP hst hd hl) hT₀
  rcases hfin.markMtTrackP hQ₀ hM hd₁ hl₁ hT₁ with hT₂ | ⟨-, hR⟩
  · exact absurd hidle₂ hT₂.1.notIdle
  · obtain ⟨r, hc, -⟩ := hT₁.1
    have hr := List.mem_filter.mp (by rw [hc]; exact List.mem_singleton_self r)
    have hb : r.byCall = true := by simpa using hr.2
    have h1 := hl.1.2.1 _ o₀ ho₀
    have h2 := h1.1.le_addrSpace
    refine ⟨by omega, fun hf => ?_, by rw [← hrq r hr.1 hb]; exact hR r hr.1 hb⟩
    rcases hf with hs | ⟨o, ho, hsh⟩
    · rw [hsc _ hs] at ho₀; cases ho₀
    · rw [ho₀] at ho; cases ho; rw [hsh] at hu₀; cases hu₀

/-- **A mark segment returns as the contract's mark event says**
(`IRun.mark`'s `MarkRet`), from a laid-out state of the discipline: on
the fast path the walk's one iteration skips the root (a scalar, which no
object is at, or a root whose count is not `is_unshared`), changing
nothing; otherwise the call's record, from the start's heap and bytes,
takes the sequential walk's iterations from its root among the other
threads' steps (`MarkMtCall.Track`: the objects it marks reserved, the
fields outside them allocated and shared, the bytes it does not write
kept), and its finish is the walk's return, its requests the segment's.
The layout is needed: in a heap not laid out, another thread's object
could overlap the unused capacity of one the call reserves, and its
marking write the call's object's bytes. -/
theorem MarkSegment.ret {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat} {σ τ : RunState}
    (h : MarkSegment A Ψ Q₀ Q hf w reqs σ τ) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (hsc : ∀ a, IsScalar a → σ.g.V.heap a = none) :
    w < addrSpace ∧
    ((IsScalar w ∨ ∃ o, σ.g.V.heap w = some o ∧ isUnshared o.1.rc = false) →
      τ.g.V = σ.g.V ∧ τ.g.rd = σ.g.rd) ∧
    MarkRet σ.g.V.heap σ.g.rd w reqs τ.g.V.heap τ.g.rd :=
  MarkSegmentP.ret h hQ₀ hM hd hl hsc

/-- **A mark segment is the contract's mark event** (`IRun.mark`), from a
laid-out state of the discipline at the call state `s`: the root a
scalar or one the call holds (a segment's start parks a reference to it
that may be the caller's frame's, a borrowed root, which no runtime
caller of `lean_mark_mt` passes and the contract's event does not
admit), in `lean_mark_mt`'s domain at the call; the event's view and
bytes the segment's end's, its requests the segment's.
At a general run index `P`; `MarkSegment.iRun` is its instance at `P = ⊥`. -/
theorem MarkSegmentP.iRun {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat} {σ τ : RunState}
    {E : RuntimeEnv A} {G : Nat → Prop} {s u : CallState} {evs : List CallEvent}
    (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (hsc : ∀ a, IsScalar a → σ.g.V.heap a = none) (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w)
    (hpre : MarkMtPre w s.view) (hrest : IRun E G (s.withView τ.g.V τ.g.rd) evs u) :
    IRun E G s (.mark w reqs τ.g.V τ.g.rd :: evs) u := by
  obtain ⟨haddr, hfp, hR⟩ := h.ret hQ₀ hM hd hl hsc
  rw [hA.view, hA.bytes] at hR
  refine .mark hroot haddr hpre (fun hf => ?_) hR hrest
  obtain ⟨h1, h2⟩ := hfp (by rw [hA.view]; exact hf)
  rw [h1, h2, hA.view, hA.bytes]; exact ⟨rfl, rfl⟩

/-- **A mark segment is the contract's mark event** (`IRun.mark`), from a
laid-out state of the discipline at the call state `s`: the root a
scalar or one the call holds (a segment's start parks a reference to it
that may be the caller's frame's, a borrowed root, which no runtime
caller of `lean_mark_mt` passes and the contract's event does not
admit), in `lean_mark_mt`'s domain at the call; the event's view and
bytes the segment's end's, its requests the segment's. -/
theorem MarkSegment.iRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat} {σ τ : RunState}
    {E : RuntimeEnv A} {G : Nat → Prop} {s u : CallState} {evs : List CallEvent}
    (h : MarkSegment A Ψ Q₀ Q hf w reqs σ τ) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (hsc : ∀ a, IsScalar a → σ.g.V.heap a = none) (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w)
    (hpre : MarkMtPre w s.view) (hrest : IRun E G (s.withView τ.g.V τ.g.rd) evs u) :
    IRun E G s (.mark w reqs τ.g.V τ.g.rd :: evs) u :=
  MarkSegmentP.iRun h hQ₀ hM hd hl hsc hA hroot hpre hrest

/-- **A failing mark segment is the contract's failed mark**
(`ICallEnd.Permitted`'s `markFailed`), under `MarkSegment.iRun`'s
premises but the scalar one: from a laid-out state of the discipline at
the call state `s`, the root a scalar or one the call holds, in
`lean_mark_mt`'s domain at the call; the end's view and bytes the
failure's (`MarkMtCall.Track.fail`). The walk's root is no scalar by the
start step's count word (`OwnStepM.markMtTrack_startP'`), so no premise
on scalars' addresses is asked.
At a general write permission `Pw`; `MarkFailSegment.permitted'` is its instance at `Pw = ⊥`
(the call policy `P` general in both). -/
theorem MarkFailSegmentP.permitted' {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat}
    {prior : List Nat} {n : Nat} {σ : RunState} {g : GState} {P : CallPolicy} {s : CallState}
    (h : MarkFailSegmentP A Ψ Q₀ Q Pw hf w prior n σ g) (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w) (hpre : MarkMtPre w s.view) :
    ICallEnd.Permitted A P s (.markFailed w prior n g.V g.rd) := by
  obtain ⟨hidle, _, _, _, _, s₀, s₁, hst, hb₀, ⟨r', hr', hbc', hw'⟩, hrun, hstep, hfl⟩ := h
  obtain ⟨w₀, M, hT₀, -, o₀, ho₀, -⟩ := hst.markMtTrack_startP' hQ₀ hM hd hidle hb₀
  have hw : w₀ = w := by
    obtain ⟨r, hc, hwr, -⟩ := hT₀.1
    have hm : r' ∈ s₀.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr', hbc'⟩
    rw [hc, List.mem_singleton] at hm
    rw [← hwr, ← hw', hm]
  subst hw
  obtain ⟨hd₁, hl₁, hT₁⟩ := hrun.markMtTrackMP hQ₀ hM (hst.discipline_mut hQ₀ hM hd).2.1 (OwnStepM.laidP hst hd hl) hT₀
  have hR := hT₁.failP hd₁ hl₁ hstep hfl
  rw [hA.view, hA.bytes] at hR
  have h1 := hl.1.2.1 _ o₀ ho₀
  have h2 := h1.1.le_addrSpace
  exact ⟨hroot, by omega, hpre, hR⟩

/-- **A failing mark segment is the contract's failed mark**
(`ICallEnd.Permitted`'s `markFailed`), under `MarkSegment.iRun`'s
premises: from a laid-out state of the discipline at the call state
`s`, the root a scalar or one the call holds, in `lean_mark_mt`'s domain
at the call; the end's view and bytes the failure's
(`MarkMtCall.Track.fail`). The scalar premise is unused: this is
`MarkFailSegmentP.permitted'`, which does not ask it.
At a general run index `P`; `MarkFailSegment.permitted` is its instance at `P = ⊥`. -/
theorem MarkFailSegmentP.permitted {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {prior : List Nat}
    {n : Nat} {σ : RunState} {g : GState} {P : CallPolicy} {s : CallState}
    (h : MarkFailSegmentP A Ψ Q₀ Q Pw hf w prior n σ g) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (_hsc : ∀ a, IsScalar a → σ.g.V.heap a = none) (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w)
    (hpre : MarkMtPre w s.view) : ICallEnd.Permitted A P s (.markFailed w prior n g.V g.rd) :=
  h.permitted' hQ₀ hM hd hl hA hroot hpre

/-- `MarkFailSegmentP.permitted'` at the write permission `Pw = ⊥`: a failing mark segment is
the contract's failed mark with no premise on scalars' addresses. -/
theorem MarkFailSegment.permitted' {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {prior : List Nat}
    {n : Nat} {σ : RunState} {g : GState} {P : CallPolicy} {s : CallState}
    (h : MarkFailSegment A Ψ Q₀ Q hf w prior n σ g) (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w) (hpre : MarkMtPre w s.view) :
    ICallEnd.Permitted A P s (.markFailed w prior n g.V g.rd) :=
  MarkFailSegmentP.permitted' h hQ₀ hM hd hl hA hroot hpre

/-- **A failing mark segment is the contract's failed mark**
(`ICallEnd.Permitted`'s `markFailed`), under `MarkSegment.iRun`'s
premises: from a laid-out state of the discipline at the call state
`s`, the root a scalar or one the call holds, in `lean_mark_mt`'s domain
at the call; the end's view and bytes the failure's
(`MarkMtCall.Track.fail`). -/
theorem MarkFailSegment.permitted {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {prior : List Nat}
    {n : Nat} {σ : RunState} {g : GState} {P : CallPolicy} {s : CallState}
    (h : MarkFailSegment A Ψ Q₀ Q hf w prior n σ g) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (hsc : ∀ a, IsScalar a → σ.g.V.heap a = none) (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w)
    (hpre : MarkMtPre w s.view) : ICallEnd.Permitted A P s (.markFailed w prior n g.V g.rd) :=
  MarkFailSegmentP.permitted h hQ₀ hM hd hl hsc hA hroot hpre

/-- **No object of a laid-out state is at a tagged scalar's address**:
an object's address is a multiple of 8 (`ObjAddrOK`). -/
theorem RunState.Laid.scalar_none {hf : Nat → Nat} {σ : RunState} (hl : σ.Laid A hf) {a : Nat}
    (ha : IsScalar a) : σ.g.V.heap a = none := by
  cases h : σ.g.V.heap a with
  | none => rfl
  | some o =>
    have := (hl.1.ok h).1.2.1
    simp only [IsScalar] at ha; omega

/-- **The call's own start of a walk is in `lean_mark_mt`'s domain**: an
own step from an idle state to one that is not is `MarkSplit.start`
(`OwnStepM.walk`), which asks `MarkPre` of its root, the call's record's. -/
theorem OwnStepM.start_markPre {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) {w : Nat} (hw : ∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) :
    MarkMtPre w s.g.V := by
  rcases h.facts_or hinv with hF | hwk
  · exact absurd (by intro r hr; rw [hF.marks] at hr; exact hidle r hr) hb
  have hnil := GState.callIdle_iff.mp hidle
  obtain ⟨r, hr, hbc, hrw⟩ := hw
  have hstep := hwk.step
  cases hstep with
  | @start w₁ o₁ M₁ parked b _ _ _ _ hPre _ _ _ _ _ _ _ _ _ hmk =>
    have hr0 : r = ⟨w₁, M₁, [w₁], markWorklistInline, [], [], false, parked, b, none⟩ := by
      have : r ∈ s'.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hbc⟩
      rw [hmk, List.filter_append, hnil] at this
      simp only [List.nil_append, List.mem_filter, List.mem_singleton] at this
      exact this.1
    subst hr0
    subst hrw
    exact hPre
  | @step i ri t x rest S hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    exfalso; apply hb
    have hri : ri.byCall = false := hidle ri (List.mem_of_getElem? hi)
    rw [GState.callIdle_iff, hmk, List.filter_set_of_false (p := fun r : Marking => r.byCall) hi ?_ hri,
      hnil]
    exact hri
  | @fail i ri t x rest S k hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    exfalso; apply hb
    have hri : ri.byCall = false := hidle ri (List.mem_of_getElem? hi)
    rw [GState.callIdle_iff, hmk, List.filter_set_of_false (p := fun r : Marking => r.byCall) hi ?_ hri,
      hnil]
    exact hri
  | @finish i ri hi _ _ _ _ _ _ _ _ _ _ _ hmk _ _ =>
    exfalso
    have := hwk.erased_byCall hi hmk
    rw [hidle ri (List.mem_of_getElem? hi)] at this; cases this

/-- **A mark segment's root is in `lean_mark_mt`'s domain** (`MarkMtPre`)
at the segment's start, from a laid-out state of the discipline: on the
fast path the root is a scalar, or a shared object, and no object is in
its `MarkSet` (the root of every object it reaches is an unshared
object, `MarkReach.root_live`, and no object is at a scalar's address,
`RunState.Laid.scalar_none`); otherwise the segment's first step is the
walk's start (`OwnStepM.start_markPre`).
At a general run index `P`; `MarkSegment.markMtPre` is its instance at `P = ⊥`. -/
theorem MarkSegmentP.markMtPre {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat}
    {reqs : List Nat} {σ τ : RunState}
    (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) :
    MarkMtPre w σ.g.V := by
  obtain ⟨hidle, -, ⟨hfast, -, -, -⟩ | ⟨_, _, _, _, _, _, s₀, _, hst, hb₀, hw, -, -, -⟩⟩ := h
  · refine ⟨?_, fun M hM c hc => ?_⟩
    · rcases hfast with hs | ⟨o, ho, -⟩
      · exact .inl hs
      · exact .inr (by simp [LeanHeap.Live, ho])
    · obtain ⟨o', ho', hu'⟩ := (hM.sound c hc).root_live
      rcases hfast with hs | ⟨o, ho, hu⟩
      · rw [hl.scalar_none hs] at ho'; cases ho'
      · rw [ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'
  · exact hst.start_markPre hd.inv hidle hb₀ hw

/-- `MarkSegmentP.markMtPre` at `P = ⊥`. -/
theorem MarkSegment.markMtPre {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat}
    {σ τ : RunState}
    (h : MarkSegment A Ψ Q₀ Q hf w reqs σ τ) (hd : Discipline Q hf σ) (hl : σ.Laid A hf) :
    MarkMtPre w σ.g.V :=
  MarkSegmentP.markMtPre h hd hl

/-- **A failing mark segment's root is in `lean_mark_mt`'s domain**
(`MarkMtPre`) at the segment's start: its first step is the walk's
start (`OwnStepM.start_markPre`).
At a general run index `P`; `MarkFailSegment.markMtPre` is its instance at `P = ⊥`. -/
theorem MarkFailSegmentP.markMtPre {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat}
    {prior : List Nat} {n : Nat} {σ : RunState} {g : GState}
    (h : MarkFailSegmentP A Ψ Q₀ Q Pw hf w prior n σ g) (hd : DisciplineP Q Pw hf σ) :
    MarkMtPre w σ.g.V := by
  obtain ⟨hidle, _, _, _, _, s₀, _, hst, hb₀, hw, -, -, -⟩ := h
  exact hst.start_markPre hd.inv hidle hb₀ hw

/-- `MarkFailSegmentP.markMtPre` at `P = ⊥`. -/
theorem MarkFailSegment.markMtPre {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {prior : List Nat}
    {n : Nat} {σ : RunState} {g : GState}
    (h : MarkFailSegment A Ψ Q₀ Q hf w prior n σ g) (hd : Discipline Q hf σ) :
    MarkMtPre w σ.g.V :=
  MarkFailSegmentP.markMtPre h hd

/-- **`MarkSegmentP.ret` from the layout**: its scalar premise is the
layout's (`RunState.Laid.scalar_none`).
At a general run index `P`; `MarkSegment.ret_of_laid` is its instance at `P = ⊥`. -/
theorem MarkSegmentP.ret_of_laid {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat}
    {reqs : List Nat} {σ τ : RunState}
    (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) :
    w < addrSpace ∧
    ((IsScalar w ∨ ∃ o, σ.g.V.heap w = some o ∧ isUnshared o.1.rc = false) →
      τ.g.V = σ.g.V ∧ τ.g.rd = σ.g.rd) ∧
    MarkRet σ.g.V.heap σ.g.rd w reqs τ.g.V.heap τ.g.rd :=
  h.ret hQ₀ hM hd hl fun _ ha => hl.scalar_none ha

/-- `MarkSegmentP.ret_of_laid` at `P = ⊥`. -/
theorem MarkSegment.ret_of_laid {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat}
    {σ τ : RunState}
    (h : MarkSegment A Ψ Q₀ Q hf w reqs σ τ) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) :
    w < addrSpace ∧
    ((IsScalar w ∨ ∃ o, σ.g.V.heap w = some o ∧ isUnshared o.1.rc = false) →
      τ.g.V = σ.g.V ∧ τ.g.rd = σ.g.rd) ∧
    MarkRet σ.g.V.heap σ.g.rd w reqs τ.g.V.heap τ.g.rd :=
  MarkSegmentP.ret_of_laid h hQ₀ hM hd hl

/-- **`MarkSegmentP.iRun` from the layout**: a mark segment is the
contract's mark event from a laid-out state of the discipline at the
call state `s`, the root a scalar or one the call holds; the scalar
premise is the layout's (`RunState.Laid.scalar_none`) and the root's
being in `lean_mark_mt`'s domain the segment's (`MarkSegmentP.markMtPre`).
`MarkSegmentP.iRun` asks both; that a root not a scalar is one the call
holds (`hroot`) stays a premise, since `MarkSplit.start` may park a
reference of the caller's frame, a borrowed root.
At a general run index `P`; `MarkSegment.iRun_of_laid` is its instance at `P = ⊥`. -/
theorem MarkSegmentP.iRun_of_laid {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat}
    {reqs : List Nat} {σ τ : RunState}
    {E : RuntimeEnv A} {G : Nat → Prop} {s u : CallState} {evs : List CallEvent}
    (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w)
    (hrest : IRun E G (s.withView τ.g.V τ.g.rd) evs u) :
    IRun E G s (.mark w reqs τ.g.V τ.g.rd :: evs) u :=
  h.iRun hQ₀ hM hd hl (fun _ ha => hl.scalar_none ha) hA hroot
    (by rw [← hA.view]; exact h.markMtPre hd hl) hrest

/-- `MarkSegmentP.iRun_of_laid` at `P = ⊥`. -/
theorem MarkSegment.iRun_of_laid {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat}
    {σ τ : RunState}
    {E : RuntimeEnv A} {G : Nat → Prop} {s u : CallState} {evs : List CallEvent}
    (h : MarkSegment A Ψ Q₀ Q hf w reqs σ τ) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w)
    (hrest : IRun E G (s.withView τ.g.V τ.g.rd) evs u) :
    IRun E G s (.mark w reqs τ.g.V τ.g.rd :: evs) u :=
  MarkSegmentP.iRun_of_laid h hQ₀ hM hd hl hA hroot hrest

/-- **`MarkFailSegmentP.permitted` from the layout**: a failing mark
segment is the contract's failed mark under `MarkSegmentP.iRun_of_laid`'s
premises; no scalar premise is asked (`MarkFailSegmentP.permitted'`) and
the root's being in `lean_mark_mt`'s domain is the segment's
(`MarkFailSegmentP.markMtPre`).
At a general run index `P`; `MarkFailSegment.permitted_of_laid` is its instance at `P = ⊥`. -/
theorem MarkFailSegmentP.permitted_of_laid {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat}
    {w : Nat} {prior : List Nat} {n : Nat} {σ : RunState} {g : GState} {P : CallPolicy} {s : CallState}
    (h : MarkFailSegmentP A Ψ Q₀ Q Pw hf w prior n σ g) (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w) :
    ICallEnd.Permitted A P s (.markFailed w prior n g.V g.rd) :=
  h.permitted' hQ₀ hM hd hl hA hroot (by rw [← hA.view]; exact h.markMtPre hd)

/-- `MarkFailSegmentP.permitted_of_laid` at `P = ⊥`. -/
theorem MarkFailSegment.permitted_of_laid {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat}
    {prior : List Nat} {n : Nat} {σ : RunState} {g : GState} {P : CallPolicy} {s : CallState}
    (h : MarkFailSegment A Ψ Q₀ Q hf w prior n σ g) (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (hA : σ.At s) (hroot : IsScalar w ∨ 0 < s.held w) :
    ICallEnd.Permitted A P s (.markFailed w prior n g.V g.rd) :=
  MarkFailSegmentP.permitted_of_laid h hQ₀ hM hd hl hA hroot

/-! ## The call's own exchange of a shared ref -/

/-- The ref exchange keeps the call's tokens. -/
theorem RefSwapEffect.lists {G : Nat → Prop} {k : RefOp} {s t : CallState} {x : Nat}
    (h : RefSwapEffect A G k s x t) : t.raw = s.raw ∧ t.resv = s.resv := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- A run state at `s` lifted, with no skip and its token lists, to a
state with `s`'s tokens is at it. -/
theorem RunState.At.liftIn_same {σ : RunState} {s t : CallState} (h : σ.At s) (hr : t.raw = s.raw)
    (hv : t.resv = s.resv) : (σ.liftIn [] t σ.g.raw σ.g.resv).At t :=
  ⟨rfl, rfl, rfl, fun _ => Iff.rfl, fun b hb => h.raw b (hr ▸ hb), fun b hb => h.resv b (hv ▸ hb),
    by rw [hr, hv]; exact h.nodup⟩

/-- **The ref exchange is the call's own exchange of that ref** (`OwnRefx`
at `x`, the step `OwnStepM.refx`) from a
run state at its call state to the lift there of its next state, in its
lift's domain (`ILifts`'s refSwap event): the exchanged ref outside the
call's own steps' `Q₀`, off the deletion list, with no `stale` slot,
reached by the call, the exchange one the discipline's caller can live
with (`RefSwapOK`, at `Q`) and the call's marking idle; the bytes
pinned by the ref's encoding when the word is kept
(`ObjAt.bytes_eq_of_ref`, the ref laid out where the call reaches
it). A swap, set or take, whose old word is not null (`RefOp.Words`), has
no get window open on the ref (`GState.PendingWF.noWindow_of_body`); a
put, into a null slot, is asked that no window is open (`hput`), since a
slot an open get has emptied is null too
(`LeanObjectModelTests.GetWindow.put_not_ownRefx`: without it a put into
such a slot is no `OwnRefx`).
At a general run index `P`; `RefSwapEffect.ownStepPut` is its instance at `P = ⊥`. -/
theorem RefSwapEffect.ownStepPutP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState}
    {k : RefOp} {s t : CallState} {x : Nat} (h : RefSwapEffect A G k s x t) (hA : σ.At s)
    (hd : DisciplineP Q Pw hf σ)
    (hl : σ.Laid A hf) (hidle : σ.g.CallIdle) (hnQ : ¬ Q₀ x) (hnD : x ∉ σ.g.D)
    (hst : ∀ z, σ.g.L.count (.stale x z) = 0) (hreach : CallAccessible hf σ x)
    (hok : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      RefSwapOK Ψ Q hf (fun y => b.refs.count y) σ.g x o b)
    (hput : k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none) :
    ∃ o b, OwnRefx A Ψ Q₀ Q hf (fun y => b.refs.count y) (fun y => o.2.refs.count y) σ
        (σ.liftIn [] t σ.g.raw σ.g.resv) x o b ∧
      ∃ size v v', o.2 = .sealed .ref size [v] ∧ b = .sealed .ref size [v'] ∧ k.Words v v' := by
  obtain ⟨o, size, v, v', rd', -, ho, hb, hvw, -, hheld, hW, hO, rfl⟩ := h
  have hV := hA.view
  have hrd := hA.bytes
  have hmine := hA.mine
  have ho' : σ.g.V.heap x = some o := by rw [hV]; exact ho
  have hle : ∀ q, σ.mine q ≤ σ.g.held q := fun q => by have := hd.held_ge q; omega
  have hc : ∀ q, (ObjBody.sealed .ref size [v']).refs.count q ≤ σ.mine q := fun q => by
    rw [hmine]; exact hheld q
  obtain ⟨hdr, body⟩ := o
  simp only at hb; subst hb
  refine ⟨_, ObjBody.sealed .ref size [v'], ⟨ho', .ref, hok _ _ ho' (by simp [LeanHeap.set]), hnQ,
    hnD, hst, hreach, (by simp only [RunState.liftIn, hV]), fun _ => rfl, fun _ => rfl, hc,
    fun q => Nat.le_trans (hc q) (hle q), ?_, ?_, List.append_nil _, rfl, rfl, rfl, rfl, rfl,
    (by simp only [RunState.liftIn]; rw [hrd]; exact hW), fun _ => hO, ?_, ?_, rfl, hidle, rfl,
    ⟨size, v, v', rfl, rfl, hvw.refSwapWords⟩, fun op hop => ?_⟩, size, v, v', rfl, rfl, hvw⟩
  · funext q; simp only [RunState.liftIn]; rw [hmine]
  · funext q; simp only [RunState.liftIn]; have := hle q; have := hc q; rw [hmine] at *; omega
  · by_cases e : v' = v
    · subst e
      left
      have hXo := hl.1.objAt ho' (by rintro (h | h); exact hnD h; exact h hreach.visible)
      simp only [RunState.liftIn]
      rw [hrd] at hXo ⊢
      exact ObjAt.bytes_eq_of_ref (o := (hdr, .sealed .ref size [v'])) rfl hXo hO hW
    · right; intro h; cases h; exact e rfl
  · funext b; simp only [RunState.liftIn]; exact propext (hA.mineTok b).symm
  · by_cases hv : v = 0
    · -- a put (a swap's or take's old word is not null): no window open on the ref is asked
      cases k with
      | swap => exact absurd hv hvw.1
      | take => exact absurd hv hvw.1
      | put => exact hput rfl op hop
    -- a swap or take: no get window is open on the ref, its word not null
    have hnw := hd.pendWF.noWindow_of_body ho' fun _ e => by cases e; exact hv rfl
    cases op with
    | refGet x' w b l =>
      simp only [PendingOp.getWord?]
      split
      · next e => subst e; exact absurd hop (hnw w b l)
      · rfl
    | _ => rfl

/-- **The ref exchange is the call's own exchange of that ref** (`OwnRefx`
at `x`, the step `OwnStepM.refx`) from a
run state at its call state to the lift there of its next state, in its
lift's domain (`ILifts`'s refSwap event): the exchanged ref outside the
call's own steps' `Q₀`, off the deletion list, with no `stale` slot,
reached by the call, the exchange one the discipline's caller can live
with (`RefSwapOK`, at `Q`) and the call's marking idle; the bytes
pinned by the ref's encoding when the word is kept
(`ObjAt.bytes_eq_of_ref`, the ref laid out where the call reaches
it). A swap, set or take, whose old word is not null (`RefOp.Words`), has
no get window open on the ref (`GState.PendingWF.noWindow_of_body`); a
put, into a null slot, is asked that no window is open (`hput`), since a
slot an open get has emptied is null too
(`LeanObjectModelTests.GetWindow.put_not_ownRefx`: without it a put into
such a slot is no `OwnRefx`). -/
theorem RefSwapEffect.ownStepPut {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState}
    {k : RefOp} {s t : CallState} {x : Nat} (h : RefSwapEffect A G k s x t) (hA : σ.At s)
    (hd : Discipline Q hf σ)
    (hl : σ.Laid A hf) (hidle : σ.g.CallIdle) (hnQ : ¬ Q₀ x) (hnD : x ∉ σ.g.D)
    (hst : ∀ z, σ.g.L.count (.stale x z) = 0) (hreach : CallAccessible hf σ x)
    (hok : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      RefSwapOK Ψ Q hf (fun y => b.refs.count y) σ.g x o b)
    (hput : k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none) :
    ∃ o b, OwnRefx A Ψ Q₀ Q hf (fun y => b.refs.count y) (fun y => o.2.refs.count y) σ
        (σ.liftIn [] t σ.g.raw σ.g.resv) x o b ∧
      ∃ size v v', o.2 = .sealed .ref size [v] ∧ b = .sealed .ref size [v'] ∧ k.Words v v' :=
  RefSwapEffect.ownStepPutP h hA hd hl hidle hnQ hnD hst hreach hok hput

/-- **A swap's (or set's) exchange is the call's own exchange of that ref**
(`RefSwapEffect.ownStepPut` at `k = .swap`, whose put-window premise asks
nothing): the merged statement's text, the contract's exchange now
labelled by its helper (`RefOp`). Its `OwnRefx` and `RefSwapOK` are the
OWN-TAKEPUT ones: `OwnRefx.words` asks only `RefSwapWords`, and the
swap's words, both not null (the merged `OwnRefx.nonnull`), are
`ownStepPut`'s second conclusion at `.swap`; `RefSwapOK` asks `rc ≤ 0`,
a stuck single-threaded receiver included.
At a general run index `P`; `RefSwapEffect.ownStep` is its instance at `P = ⊥`. -/
theorem RefSwapEffect.ownStepP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState}
    {s t : CallState} {x : Nat} (h : RefSwapEffect A G .swap s x t) (hA : σ.At s)
    (hd : DisciplineP Q Pw hf σ)
    (hl : σ.Laid A hf) (hidle : σ.g.CallIdle) (hnQ : ¬ Q₀ x) (hnD : x ∉ σ.g.D)
    (hst : ∀ z, σ.g.L.count (.stale x z) = 0) (hreach : CallAccessible hf σ x)
    (hok : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      RefSwapOK Ψ Q hf (fun y => b.refs.count y) σ.g x o b) :
    ∃ o b, OwnRefx A Ψ Q₀ Q hf (fun y => b.refs.count y) (fun y => o.2.refs.count y) σ
        (σ.liftIn [] t σ.g.raw σ.g.resv) x o b :=
  let ⟨o, b, hx, _⟩ := h.ownStepPutP hA hd hl hidle hnQ hnD hst hreach hok fun e => nomatch e
  ⟨o, b, hx⟩

/-- **A swap's (or set's) exchange is the call's own exchange of that ref**
(`RefSwapEffect.ownStepPut` at `k = .swap`, whose put-window premise asks
nothing): the merged statement's text, the contract's exchange now
labelled by its helper (`RefOp`). Its `OwnRefx` and `RefSwapOK` are the
OWN-TAKEPUT ones: `OwnRefx.words` asks only `RefSwapWords`, and the
swap's words, both not null (the merged `OwnRefx.nonnull`), are
`ownStepPut`'s second conclusion at `.swap`; `RefSwapOK` asks `rc ≤ 0`,
a stuck single-threaded receiver included. -/
theorem RefSwapEffect.ownStep {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState}
    {s t : CallState} {x : Nat} (h : RefSwapEffect A G .swap s x t) (hA : σ.At s)
    (hd : Discipline Q hf σ)
    (hl : σ.Laid A hf) (hidle : σ.g.CallIdle) (hnQ : ¬ Q₀ x) (hnD : x ∉ σ.g.D)
    (hst : ∀ z, σ.g.L.count (.stale x z) = 0) (hreach : CallAccessible hf σ x)
    (hok : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      RefSwapOK Ψ Q hf (fun y => b.refs.count y) σ.g x o b) :
    ∃ o b, OwnRefx A Ψ Q₀ Q hf (fun y => b.refs.count y) (fun y => o.2.refs.count y) σ
        (σ.liftIn [] t σ.g.raw σ.g.resv) x o b :=
  RefSwapEffect.ownStepP h hA hd hl hidle hnQ hnD hst hreach hok

/-- **What the lift asks of a ref exchange, on the path its count chooses**
(trusted, docs/TRUST.md; `ILiftsP`'s and `IRestartsP`'s ref-exchange
clause, the receiver's authority `auth` their argument: the call's
references at the lifted state, `σ.mine`, and at the call state,
`s.held`), from the run state `σ`, of the exchange of the ref `x` by the
helper `k` to the call state `t`, at the ref's body `o` before it and `b`
after:
- on the atomic path (`o.1.rc ≤ 0`, `ref_maybe_mt`): the own-step domain
  of the exchange (`RefSwapOK`) and, for a put (into a null slot,
  `RefOp.Words`), no get window open on the ref (an open window's ref
  holds null too, `OwnRefx.noWin`);
- on the single-threaded path (`0 < o.1.rc`: `lean_st_ref_swap`,
  `lean_st_ref_take`, `lean_st_ref_put` store in place, with no
  compare-and-swap and no marking): the store as an in-place update of
  the ref (`OwnRefUpd`, `OwnStepM.update` at the ref), the call holding
  the ref beyond what the store takes in (`b.refs.count x < auth x`),
  the caller's frame holding it (`0 < hf x`), or, held by neither beyond
  what the store takes in, an object the call reaches, other than the
  ref, having an owning edge to it, which the store leaves (a ref borrowed from a
  field, `@& Ref`, REFST-BORROW; `OwnStepM.update`'s third `own`
  disjunct, as `UpdateStep.recv`'s second admits it for another
  thread), and the update's keep rule
  for the caller's level and each suspended caller's (`UpdateKeeps`).
  No get window is open on an unshared ref (`GState.PendingWF`), so a put
  there asks none. -/
def RefSwapDom (Ψ : RetPolicy) (Q : Nat → Prop) (hf auth : Nat → Nat) (σ : RunState) (k : RefOp)
    (x : Nat) (t : CallState) : Prop :=
  ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
    (o.1.rc ≤ 0 → RefSwapOK Ψ Q hf (fun y => b.refs.count y) σ.g x o b ∧
        (k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none)) ∧
      (0 < o.1.rc → (b.refs.count x < auth x ∨ 0 < hf x ∨
          ∃ z, z ≠ x ∧ CallAccessible hf σ z ∧ σ.g.OwnsEdge z x) ∧
        UpdateKeeps x hf ((Q, hf) :: Ψ) σ.g (σ.liftIn [] t σ.g.raw σ.g.resv).g)

/-- A ref exchange's ref before and after it. -/
theorem RefSwapEffect.heap {G : Nat → Prop} {k : RefOp} {s t : CallState} {x : Nat}
    (h : RefSwapEffect A G k s x t) :
    ∃ o b, s.view.heap x = some o ∧ t.view.heap x = some (o.1, b) := by
  obtain ⟨o, size, v, v', rd', -, ho, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨o, .sealed .ref size [v'], ho, by simp [LeanHeap.set]⟩

/-- A one-word ref body's references: its word, unless a scalar or null
(`ObjBody.refWord`). -/
theorem ObjBody.ref_refs_count_refWord (size v w z : Nat) :
    (ObjBody.sealed .ref size [w]).refs.count z =
      (if (ObjBody.sealed .ref size [v]).refWord w then single w else fun _ => 0) z := by
  simp only [ObjBody.refs, ObjBody.refWord, List.filter]
  by_cases hw : (!decide (IsScalar w) && w != 0) = true
  · simp only [hw, ↓reduceIte, single]
    by_cases e : z = w
    · subst e; simp
    · simp [Ne.symm e, e]
  · simp only [Bool.not_eq_true] at hw
    simp [hw]

/-- **A ref exchange on the single-threaded path is the call's own
in-place store into the ref** (`OwnRefUpd`, `OwnStepM.update` at the ref):
at a positive count, from a state of the discipline at the exchange's
start, the call's marking idle, the ref outside `Q₀` and off the deletion
list, with no `stale` slot, reached by the call, the call holding it
beyond what the store takes in, its caller's frame holding it, or,
held by neither beyond what the store takes in, an object the call
reaches, other than the ref, having an owning edge to it (REFST-BORROW), and the update's keep rule. The store takes the new
word's reference from the call and gives the old word's to it (`UpdateAct.store`, `SlotStore.ref`);
the ref is unshared, so the other threads neither reach it nor are
deleting from it (`RunState.ThreadLocal`).
At a general run index `P`; `RefSwapEffect.ownRefUpd` is its instance at `P = ⊥`. -/
theorem RefSwapEffect.ownRefUpdP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState}
    {k : RefOp} {s t : CallState} {x : Nat} (h : RefSwapEffect A G k s x t) (hA : σ.At s)
    (hd : DisciplineP Q Pw hf σ) (hidle : σ.g.CallIdle) (hnQ : ¬ Q₀ x) (hnD : x ∉ σ.g.D)
    (hst : ∀ z, σ.g.L.count (.stale x z) = 0) (hreach : CallAccessible hf σ x)
    {o : Obj} (ho : σ.g.V.heap x = some o) (hpos : 0 < o.1.rc)
    (hauth : ∀ b, t.view.heap x = some (o.1, b) → b.refs.count x < σ.mine x ∨ 0 < hf x ∨
      ∃ z, z ≠ x ∧ CallAccessible hf σ z ∧ σ.g.OwnsEdge z x)
    (hkeep : UpdateKeeps x hf ((Q, hf) :: Ψ) σ.g (σ.liftIn [] t σ.g.raw σ.g.resv).g) :
    ∃ c p o', OwnRefUpd A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o o' ∧
      ∃ size v v', o.2 = .sealed .ref size [v] ∧ o'.2 = .sealed .ref size [v'] ∧ k.Words v v' := by
  obtain ⟨o₁, size, v, v', rd', -, ho₁, hb, hvw, -, hheld, hW, hO, rfl⟩ := h
  have hV := hA.view
  have hrd := hA.bytes
  have hmine := hA.mine
  have : o = o₁ := by rw [hV] at ho; exact Option.some.inj (ho.symm.trans ho₁)
  subst this
  have hle : ∀ q, σ.mine q ≤ σ.g.held q := fun q => by have := hd.held_ge q; omega
  have hc : ∀ q, (ObjBody.sealed .ref size [v']).refs.count q ≤ σ.mine q := fun q => by
    rw [hmine]; exact hheld q
  obtain ⟨hdr, body⟩ := o
  simp only at hb; subst hb
  have hauth' := hauth (.sealed .ref size [v']) (by simp [LeanHeap.set])
  have hcc := ObjBody.ref_refs_count_refWord size v v'
  have hpc := ObjBody.ref_refs_count_refWord size v v
  have hunsh : isUnshared hdr.rc = true := by
    simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq]; exact .inl hpos
  refine ⟨_, _, (hdr, .sealed .ref size [v']), ⟨{
      obj := ho
      act := .store .ref
      guard := hpos
      notQ := hnQ
      notD := hnD
      noStale := hst
      consumed_le := fun q => by rw [← hcc]; exact Nat.le_trans (hc q) (hle q)
      recv := by
        rw [← hcc]
        rcases hauth' with h | h | ⟨z, hzx, -, hz⟩
        · exact .inl (Nat.lt_of_lt_of_le h (hle x))
        · exact .inl (by have := hd.held_ge x; have := hc x; omega)
        · exact .inr ⟨⟨size, [v], .inl rfl⟩, z, hzx, hz⟩
      view := by simp only [RunState.liftIn, hV]
      held := by
        funext q; simp only [RunState.liftIn]; rw [← hcc, ← hpc]
        have := hle q; have := hc q; rw [hmine] at *; omega
      ledger := List.append_nil _
      D := rfl
      dels := rfl
      raw := rfl
      resv := rfl
      marks := rfl
      pend := rfl
      writes := by simp only [RunState.liftIn]; rw [hrd]; exact hW
      objAt := fun _ => hO
      padded := fun _ _ _ he => nomatch he }, ?_, hd.threadLocal x _ hreach ho hunsh,
    fun q => by rw [← hcc]; exact hc q, ?_, ?_, rfl, hidle, hkeep⟩, size, v, v', rfl, rfl, hvw⟩
  · rw [← hcc]
    exact hauth'.imp_right (Or.imp (fun h => ⟨size, [v], .inl rfl, h⟩) fun h => ⟨⟨size, [v], rfl⟩, h⟩)
  · funext q; simp only [RunState.liftIn]; rw [hmine, ← hcc, ← hpc]
  · funext b; simp only [RunState.liftIn]; exact propext (hA.mineTok b).symm

/-- **A ref exchange on the single-threaded path is the call's own
in-place store into the ref** (`OwnRefUpd`, `OwnStepM.update` at the ref):
at a positive count, from a state of the discipline at the exchange's
start, the call's marking idle, the ref outside `Q₀` and off the deletion
list, with no `stale` slot, reached by the call, the call holding it
beyond what the store takes in, its caller's frame holding it, or,
held by neither beyond what the store takes in, an object the call
reaches, other than the ref, having an owning edge to it (REFST-BORROW), and the update's keep rule. The store takes the new
word's reference from the call and gives the old word's to it (`UpdateAct.store`, `SlotStore.ref`);
the ref is unshared, so the other threads neither reach it nor are
deleting from it (`RunState.ThreadLocal`). -/
theorem RefSwapEffect.ownRefUpd {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState}
    {k : RefOp} {s t : CallState} {x : Nat} (h : RefSwapEffect A G k s x t) (hA : σ.At s)
    (hd : Discipline Q hf σ) (hidle : σ.g.CallIdle) (hnQ : ¬ Q₀ x) (hnD : x ∉ σ.g.D)
    (hst : ∀ z, σ.g.L.count (.stale x z) = 0) (hreach : CallAccessible hf σ x)
    {o : Obj} (ho : σ.g.V.heap x = some o) (hpos : 0 < o.1.rc)
    (hauth : ∀ b, t.view.heap x = some (o.1, b) → b.refs.count x < σ.mine x ∨ 0 < hf x ∨
      ∃ z, z ≠ x ∧ CallAccessible hf σ z ∧ σ.g.OwnsEdge z x)
    (hkeep : UpdateKeeps x hf ((Q, hf) :: Ψ) σ.g (σ.liftIn [] t σ.g.raw σ.g.resv).g) :
    ∃ c p o', OwnRefUpd A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o o' ∧
      ∃ size v v', o.2 = .sealed .ref size [v] ∧ o'.2 = .sealed .ref size [v'] ∧ k.Words v v' :=
  RefSwapEffect.ownRefUpdP h hA hd hidle hnQ hnD hst hreach ho hpos hauth hkeep

/-! ## What the lift asks of each event -/

/-- **What a call's run among other threads asks to be a run of the
call's own steps and the other threads'** (trusted, docs/TRUST.md),
from the run state `σ` the call state `s` lifts to, through the events
`evs`, for the objects `Q₀` the call's own steps protect (the caller's
others, `Q`, it may update in place), the caller's frame `hf`, the
call's declared globals `G` and what is asked at the end, `Fin`:
- no event: `Fin` at `σ` and `s`;
- an operation of the call's to `t`: the call's own marking idle at
  `σ` (`GState.CallIdle`), the operation in its domain there
  (`LiftStepOK`, at `Q₀`), and, for each record of skips `K₂` it may
  leave (`CallStepSkips`), the rest asked at the lift of `σ` to `t`
  (`RunState.liftIn`: `σ`'s ledger followed by `K₂`, the global token
  lists as the operation leaves them, `tokNext`);
- the other threads' change to the view `V` and bytes `rd`: for every
  step of theirs (`OtherStep`, at `Q`) from `σ` to a state at `V` and
  `rd`, the rest asked there, at `s` with that view and bytes
  (`CallState.withView`). The event fixes only the view and bytes, so
  every other threads' step leaving them is asked, the actual one among
  them; an event no step of theirs from `σ` leaves (another thread
  releasing a reference it does not hold) asks nothing;
- the call's `lean_mark_mt(w)` returning at `V` and `rd`: the call's
  own marking idle at `σ`, and for every mark segment (`MarkSegment`, at
  `Q`) from `σ` to a state at `V` and `rd`, the rest asked there, at `s`
  with that view and bytes. As for the other threads' event, the
  segment is not the lift's to build: its walk's iterations interleave
  with their steps;
- the call's exchange of the ref `x` to `t` by the helper `k` (a swap,
  set, take or put): the call's own marking idle at `σ`, `x` outside `Q₀`,
  off the deletion list, with no `stale` slot, reached by the call
  (`CallAccessible`), the exchange's domain `RefSwapDom` at the call's
  own references `σ.mine` (on the atomic path, `rc ≤ 0`, the exchange of
  `x`'s body for its body in `t` `RefSwapOK` at `Q`, `OwnStepM.refx`'s
  domain, its other clauses following from the contract,
  `RefSwapEffect.ownStepPut`, and for a put no get window open on `x`,
  `k = .put → …`, of a swap or take asking nothing; on the
  single-threaded path, `0 < rc`, the store's authority, the call's
  references or its caller's frame holding `x`, or, held by neither
  beyond what the store takes in (a ref borrowed from a field, `@& Ref`,
  REFST-BORROW), an object the call
  reaches, other than `x`,
  having an owning edge to it, and `UpdateKeeps`, `OwnStepM.update`'s
  domain, `RefSwapEffect.ownRefUpd`), and the rest asked at the lift of
  `σ` to `t` with no skip and the global token lists kept.
Each rest is asked only of a state of the discipline at `Q`, laid out,
with well-formed tokens, which every lifted run to it keeps (`ILifts.fin`).
An event of the other threads' changes the call's references and
tokens by none (`OtherStep.mine_eq`, `OtherStep.tokens`), as `IRun`'s
event keeps them. At a write permission `P` (SC-2): the other threads' steps asked are `OtherStepP` at `P` (which may write a shared object of `Q ∩ P`, `SharedWrite`), the segments `MarkSegmentP` and the states `DisciplineP Q P`; `ILifts` is the instance at `P = ⊥`. -/
def ILiftsP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop
  | σ, s, [] => Fin σ s
  | σ, s, .own t :: evs => σ.g.CallIdle ∧ LiftStepOK Q₀ hf G σ s t ∧
      ∀ K₂, CallStepSkips s t K₂ →
        DisciplineP Q P hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
        ILiftsP A Ψ Q₀ Q P hf G Fin
          (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∀ c p σ', OtherStepP A Ψ Q P hf c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      DisciplineP Q P hf σ' → σ'.Laid A hf → σ'.g.TokensOK →
        ILiftsP A Ψ Q₀ Q P hf G Fin σ' (s.withView V rd) evs
  | σ, s, .mark w reqs V rd :: evs => σ.g.CallIdle ∧ MarkDom Q₀ σ.g.V.heap w ∧
      ∀ τ, MarkSegmentP A Ψ Q₀ Q P hf w reqs σ τ → τ.g.V = V → τ.g.rd = rd →
        DisciplineP Q P hf τ → τ.Laid A hf → τ.g.TokensOK →
          ILiftsP A Ψ Q₀ Q P hf G Fin τ (s.withView V rd) evs
  | σ, _, .refSwap k x t :: evs => σ.g.CallIdle ∧ ¬ Q₀ x ∧ x ∉ σ.g.D ∧
      (∀ z, σ.g.L.count (.stale x z) = 0) ∧ CallAccessible hf σ x ∧
      RefSwapDom Ψ Q hf σ.mine σ k x t ∧
      (DisciplineP Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) → (σ.liftIn [] t σ.g.raw σ.g.resv).Laid A hf →
        (σ.liftIn [] t σ.g.raw σ.g.resv).g.TokensOK →
          ILiftsP A Ψ Q₀ Q P hf G Fin (σ.liftIn [] t σ.g.raw σ.g.resv) t evs)

/-- `ILiftsP` with no slot of an object of `Q` written by the other threads (`P = ⊥`). -/
abbrev ILifts (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop :=
  ILiftsP A Ψ Q₀ Q (fun _ => False) hf G Fin

/-- **The other threads' steps an observed run takes**, from the run
state `σ` the call state `s` lifts to, through the events `evs`, as
`ILifts` recurses: an operation's, after each record of skips it may
leave; for each other threads' event, a step of theirs (`OtherStep`, at
`Q`) from `σ` to a state at its view and bytes, the rest from there;
for each mark, a segment (`MarkSegment`) from `σ` to a state at its view
and bytes, the rest from there; for each ref exchange, the rest at its
lifted next state;
each rest asked only of a state of the discipline at `Q`, laid out, with
well-formed tokens, as `ILifts`'s.
Not what the code's contract asks: the premise under which
`ILifts.trace` builds a lifted run, met by an observation with no other
threads' event (`IEnvSteps.own`). Its operation case asks every record
of skips, so an actual interleaving, which takes one, need not give it;
an interleaved application reads the lifted run it took directly
(`ILifts.fin`). At a write permission `P` (SC-2), as `ILiftsP`, its segments' own steps protecting `Q₀`; `IEnvSteps` is the instance at `P = ⊥`. -/
def IEnvStepsP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) :
    RunState → CallState → List CallEvent → Prop
  | _, _, [] => True
  | σ, s, .own t :: evs => ∀ K₂, CallStepSkips s t K₂ →
      DisciplineP Q P hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
      IEnvStepsP A Ψ Q₀ Q P hf
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∃ c p σ', OtherStepP A Ψ Q P hf c p σ σ' ∧ σ'.g.V = V ∧ σ'.g.rd = rd ∧
      (DisciplineP Q P hf σ' → σ'.Laid A hf → σ'.g.TokensOK → IEnvStepsP A Ψ Q₀ Q P hf σ' (s.withView V rd) evs)
  | σ, s, .mark w reqs V rd :: evs => ∃ τ, MarkSegmentP A Ψ Q₀ Q P hf w reqs σ τ ∧ τ.g.V = V ∧ τ.g.rd = rd ∧
      (DisciplineP Q P hf τ → τ.Laid A hf → τ.g.TokensOK → IEnvStepsP A Ψ Q₀ Q P hf τ (s.withView V rd) evs)
  | σ, _, .refSwap _ _ t :: evs =>
      DisciplineP Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) → (σ.liftIn [] t σ.g.raw σ.g.resv).Laid A hf →
      (σ.liftIn [] t σ.g.raw σ.g.resv).g.TokensOK →
        IEnvStepsP A Ψ Q₀ Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) t evs

/-- `IEnvStepsP` with no slot of an object of `Q` written by the other threads (`P = ⊥`). -/
abbrev IEnvSteps (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) :
    RunState → CallState → List CallEvent → Prop :=
  IEnvStepsP A Ψ Q₀ Q (fun _ => False) hf

/-- An observation of the call's operations alone takes no other
threads' step. At a general run index `P`; `IEnvSteps.own` is its instance at `P = ⊥`. -/
theorem IEnvStepsP.own {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} :
    ∀ (tr : List CallState) (σ : RunState) (s : CallState), IEnvStepsP A Ψ Q₀ Q Pw hf σ s (tr.map .own)
  | [], _, _ => trivial
  | _ :: tr, _, _ => fun _ _ _ _ _ => IEnvStepsP.own tr _ _

/-- An observation of the call's operations alone takes no other
threads' step. -/
theorem IEnvSteps.own {Q₀ Q : Nat → Prop} {hf : Nat → Nat} :
    ∀ (tr : List CallState) (σ : RunState) (s : CallState), IEnvSteps A Ψ Q₀ Q hf σ s (tr.map .own)
  | tr, σ, s => IEnvStepsP.own tr σ s

/-- **A lifted run of an observation**, from the run state `σ` the call
state `s` lifts to, through the events `evs`, to `τ`: for each of the
call's operations, a run of its own steps alone, no other threads' step
among them, to the lift of `σ` to its
next state (`RunState.liftIn`, `σ`'s ledger followed by a record of
skips `K₂` the operation may leave, the global token lists as it leaves
them, `tokNext`); for each other threads' event, a step of theirs
(`OtherStep`, at `Q`) to a state at its view and bytes; for each of
the call's marks, a mark segment (`MarkSegment`) to a state at its view
and bytes; for each of its ref exchanges, its own exchange of that ref, its words
its helper's (`RefOp.Words` of the event's label), to the lift of `σ` to
its next state with no skip: on the atomic path `OwnRefx` at `x` (the
step `OwnStepM.refx`, `refSwap`), on the single-threaded path an
`OwnRefUpd` at `x` (the step `OwnStepM.update`, `refSwapUpd`), whose
words and bodies premise makes it the exchange of the ref.
So every other threads'
step of a lifted run is one the observation names, or one inside a
mark, between its start and its finish: an operation's run admits none
(`GRun` with no environment step), which `CallStep.liftOwnIn` gives for
any environment. The trace of an
interleaved execution as the model runs it: `ILifts` gives `Fin` at
the end of every one (`ILifts.fin`), and `IEnvSteps` that one exists
(`ILifts.trace`). At a write permission `P` (SC-2), as `ILiftsP`; `ILiftTrace` is the instance at `P = ⊥`. -/
inductive ILiftTraceP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) :
    RunState → CallState → List CallEvent → RunState → Prop
  | nil (σ : RunState) (s : CallState) : ILiftTraceP A Ψ Q₀ Q P hf σ s [] σ
  | own {σ τ : RunState} {s t : CallState} {evs : List CallEvent} {K₂ : List InFlight}
      {c p : Nat → Nat} :
      CallStepSkips s t K₂ →
      GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      ILiftTraceP A Ψ Q₀ Q P hf
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs τ →
      ILiftTraceP A Ψ Q₀ Q P hf σ s (.own t :: evs) τ
  | env {σ σ' τ : RunState} {s : CallState} {V : AllocView} {rd : ByteReader}
      {evs : List CallEvent} {c p : Nat → Nat} :
      OtherStepP A Ψ Q P hf c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      ILiftTraceP A Ψ Q₀ Q P hf σ' (s.withView V rd) evs τ →
      ILiftTraceP A Ψ Q₀ Q P hf σ s (.env V rd :: evs) τ
  | mark {σ σ' τ : RunState} {s : CallState} {w : Nat} {reqs : List Nat} {V : AllocView}
      {rd : ByteReader}
      {evs : List CallEvent} :
      MarkSegmentP A Ψ Q₀ Q P hf w reqs σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      ILiftTraceP A Ψ Q₀ Q P hf σ' (s.withView V rd) evs τ →
      ILiftTraceP A Ψ Q₀ Q P hf σ s (.mark w reqs V rd :: evs) τ
  | refSwap {σ τ : RunState} {s t : CallState} {k : RefOp} {x : Nat} {evs : List CallEvent}
      {c p : Nat → Nat}
      {o : Obj} {b : ObjBody} :
      OwnRefx A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o b →
      (∃ size v v', o.2 = .sealed .ref size [v] ∧ b = .sealed .ref size [v'] ∧ k.Words v v') →
      ILiftTraceP A Ψ Q₀ Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ →
      ILiftTraceP A Ψ Q₀ Q P hf σ s (.refSwap k x t :: evs) τ
  | refSwapUpd {σ τ : RunState} {s t : CallState} {k : RefOp} {x : Nat} {evs : List CallEvent}
      {c p : Nat → Nat} {o o' : Obj} :
      OwnRefUpd A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o o' →
      (∃ size v v', o.2 = .sealed .ref size [v] ∧ o'.2 = .sealed .ref size [v'] ∧ k.Words v v') →
      ILiftTraceP A Ψ Q₀ Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ →
      ILiftTraceP A Ψ Q₀ Q P hf σ s (.refSwap k x t :: evs) τ

/-- `ILiftTraceP` with no slot of an object of `Q` written by the other threads (`P = ⊥`). -/
abbrev ILiftTrace (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) :
    RunState → CallState → List CallEvent → RunState → Prop :=
  ILiftTraceP A Ψ Q₀ Q (fun _ => False) hf

/-! `ILiftTrace`'s constructors under their names, at `P = ⊥`. -/

theorem ILiftTrace.nil {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (σ : RunState) (s : CallState) :
    ILiftTrace A Ψ Q₀ Q hf σ s [] σ :=
  ILiftTraceP.nil σ s

theorem ILiftTrace.own {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState} {s t : CallState}
    {evs : List CallEvent} {K₂ : List InFlight} {c p : Nat → Nat} (hk : CallStepSkips s t K₂)
    (hr : GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)))
    (h : ILiftTrace A Ψ Q₀ Q hf
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs τ) :
    ILiftTrace A Ψ Q₀ Q hf σ s (.own t :: evs) τ :=
  ILiftTraceP.own hk hr h

theorem ILiftTrace.env {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {σ σ' τ : RunState} {s : CallState}
    {V : AllocView} {rd : ByteReader} {evs : List CallEvent} {c p : Nat → Nat}
    (hs : OtherStep A Ψ Q hf c p σ σ') (hV : σ'.g.V = V) (hrd : σ'.g.rd = rd)
    (h : ILiftTrace A Ψ Q₀ Q hf σ' (s.withView V rd) evs τ) :
    ILiftTrace A Ψ Q₀ Q hf σ s (.env V rd :: evs) τ :=
  ILiftTraceP.env hs hV hrd h

theorem ILiftTrace.mark {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {σ σ' τ : RunState} {s : CallState}
    {w : Nat} {reqs : List Nat} {V : AllocView} {rd : ByteReader} {evs : List CallEvent}
    (hS : MarkSegment A Ψ Q₀ Q hf w reqs σ σ') (hV : σ'.g.V = V) (hrd : σ'.g.rd = rd)
    (h : ILiftTrace A Ψ Q₀ Q hf σ' (s.withView V rd) evs τ) :
    ILiftTrace A Ψ Q₀ Q hf σ s (.mark w reqs V rd :: evs) τ :=
  ILiftTraceP.mark hS hV hrd h

theorem ILiftTrace.refSwap {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState} {s t : CallState}
    {k : RefOp} {x : Nat} {evs : List CallEvent} {c p : Nat → Nat} {o : Obj} {b : ObjBody}
    (hx : OwnRefx A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o b)
    (hw : ∃ size v v', o.2 = .sealed .ref size [v] ∧ b = .sealed .ref size [v'] ∧ k.Words v v')
    (h : ILiftTrace A Ψ Q₀ Q hf (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ) :
    ILiftTrace A Ψ Q₀ Q hf σ s (.refSwap k x t :: evs) τ :=
  ILiftTraceP.refSwap hx hw h

theorem ILiftTrace.refSwapUpd {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState} {s t : CallState}
    {k : RefOp} {x : Nat} {evs : List CallEvent} {c p : Nat → Nat} {o o' : Obj}
    (hx : OwnRefUpd A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o o')
    (hw : ∃ size v v', o.2 = .sealed .ref size [v] ∧ o'.2 = .sealed .ref size [v'] ∧ k.Words v v')
    (h : ILiftTrace A Ψ Q₀ Q hf (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ) :
    ILiftTrace A Ψ Q₀ Q hf σ s (.refSwap k x t :: evs) τ :=
  ILiftTraceP.refSwapUpd hx hw h

/-- A lifted run is a run of the call's own steps and the other
threads'. At a general run index `P`; `ILiftTrace.grun` is its instance at `P = ⊥`. -/
theorem ILiftTraceP.grun {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState} {s : CallState}
    {evs : List CallEvent} (h : ILiftTraceP A Ψ Q₀ Q Pw hf σ s evs τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ τ := by
  induction h with
  | nil σ _ => exact ⟨_, _, .done σ⟩
  | own _ hr _ ih =>
    obtain ⟨c, p, hr'⟩ := ih
    exact ⟨_, _, (hr.mono (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim).append hr'⟩
  | env hO _ _ _ ih => obtain ⟨c, p, hr'⟩ := ih; exact ⟨_, _, .env hO hr'⟩
  | mark hS _ _ _ ih =>
    obtain ⟨c, p, hr'⟩ := ih
    obtain ⟨_, _, hr⟩ := MarkSegmentP.grun hS
    exact ⟨_, _, hr.append hr'⟩
  | refSwap hs _ _ ih => obtain ⟨c, p, hr'⟩ := ih; exact ⟨_, _, .own (.refx hs) hr'⟩
  | refSwapUpd hs _ _ ih => obtain ⟨c, p, hr'⟩ := ih; exact ⟨_, _, .own hs.ownStepM hr'⟩

/-- A lifted run is a run of the call's own steps and the other
threads'. -/
theorem ILiftTrace.grun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState} {s : CallState}
    {evs : List CallEvent} (h : ILiftTrace A Ψ Q₀ Q hf σ s evs τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ τ :=
  ILiftTraceP.grun h

/-- **A lifted run of an observation of the call's operations alone
takes no other threads' step**: each operation's run admits none
(`ILiftTrace.own`), and there is no other threads' event.
At a general run index `P`; `ILiftTrace.grun_own` is its instance at `P = ⊥`. -/
theorem ILiftTraceP.grun_own {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} :
    ∀ {tr : List CallState} {σ τ : RunState} {s : CallState},
      ILiftTraceP A Ψ Q₀ Q Pw hf σ s (tr.map .own) τ →
      ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ τ
  | [], _, _, _, h => by cases h; exact ⟨_, _, .done _⟩
  | _ :: _, _, _, _, h => by
    cases h with
    | own _ hr htr =>
      obtain ⟨c, p, hr'⟩ := ILiftTraceP.grun_own htr
      exact ⟨_, _, hr.append hr'⟩

/-- **A lifted run of an observation of the call's operations alone
takes no other threads' step**: each operation's run admits none
(`ILiftTrace.own`), and there is no other threads' event. -/
theorem ILiftTrace.grun_own {Q₀ Q : Nat → Prop} {hf : Nat → Nat} :
    ∀ {tr : List CallState} {σ τ : RunState} {s : CallState},
      ILiftTrace A Ψ Q₀ Q hf σ s (tr.map .own) τ →
      ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ τ
  | _, _, _, _, h => ILiftTraceP.grun_own h

/-- **No lifted run passes a mark outside the mark domain** (S2): from
a state whose global invariant holds, a lifted run (`ILiftTraceP`) whose
next event is the call's `lean_mark_mt(w)` takes a mark segment there
(`ILiftTraceP.mark`), which exists only in `MarkDom`
(`MarkSegmentP.markDom`). So `ILiftsP`'s mark domain, which a lifted run
is the only way to use (`ILiftsP.fin`, `ILiftsP.trace`), excludes only
marks through which those said nothing. -/
theorem ILiftTraceP.not_of_markDom {Q₀ Q P : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState}
    {s : CallState} {w : Nat} {reqs : List Nat} {V : AllocView} {rd : ByteReader}
    {evs : List CallEvent} (hinv : σ.g.Inv) (hD : ¬ MarkDom Q₀ σ.g.V.heap w) :
    ¬ ILiftTraceP A Ψ Q₀ Q P hf σ s (.mark w reqs V rd :: evs) τ := by
  intro h
  cases h with
  | mark hS _ _ _ => exact hD (hS.markDom hinv)

/-- **The other threads' steps of an observation name no segment of a
mark outside the mark domain** (S2): `IEnvStepsP`'s mark case asks a
segment, which exists only in `MarkDom` (`MarkSegmentP.markDom`); so
`ILiftsP.trace` builds no lifted run through such a mark. -/
theorem IEnvStepsP.not_of_markDom {Q₀ Q P : Nat → Prop} {hf : Nat → Nat} {σ : RunState}
    {s : CallState} {w : Nat} {reqs : List Nat} {V : AllocView} {rd : ByteReader}
    {evs : List CallEvent} (hinv : σ.g.Inv) (hD : ¬ MarkDom Q₀ σ.g.V.heap w) :
    ¬ IEnvStepsP A Ψ Q₀ Q P hf σ s (.mark w reqs V rd :: evs) := by
  rintro ⟨τ, hS, -⟩
  exact hD (hS.markDom hinv)

section Run

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {G : Nat → Prop}
  {Fin : RunState → CallState → Prop}

/-- **What the lift asks holds at the end of every lifted run**: from a
run state at the run's first call state, of the discipline at `Q`, laid
out, with well-formed tokens, under what the lift asks (`ILifts`), the
call's own steps protecting `Q₀` (the rest of `Q` held by the caller's
frame, `hM`), every lifted run of the observation (`ILiftTrace`) ends at
a state at the run's last call state where `Fin` holds: the discipline,
the layout and the tokens carried along each part (`GRun.callMut`,
`GRun.laidMut`, `GRun.tokensMut`, `OtherStep.discipline`,
`OtherStep.laid`, `EnvStep.tokens`), the tokens' places too
(`RunState.At.liftIn_next`, `OtherStep.tok_mem`).
At a general run index `P`; `ILifts.fin` is its instance at `P = ⊥`. -/
theorem ILiftsP.fin {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    ∀ {σ τ : RunState}, ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs → ILiftTraceP A Ψ Q₀ Q Pw hf σ s evs τ →
      σ.At s → DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK → τ.At u ∧ Fin τ u := by
  induction h with
  | nil s => intro σ τ hI htr hA _ _ _; cases htr; exact ⟨hA, hI⟩
  | @own s t u evs hs _ ih =>
    intro σ τ hI htr hA hd hl ht
    obtain ⟨-, -, hk⟩ := hI
    cases htr with
    | own hS hr₀ htr =>
    have hr := hr₀.mono (env' := OtherStepP A Ψ Q Pw hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
    have hd₁ := (hr.callMutP hd hQ₀ hM).1
    have hl₁ := hr.laidMutP hd hQ₀ hM hl
    have ht₁ := hr.tokensMutP hd hQ₀ hM hl ht
    exact ih (hk _ hS hd₁ hl₁ ht₁) htr (hA.liftIn_next hnd) hd₁ hl₁ ht₁
  | @env s u V rd evs _ ih =>
    intro σ τ hI htr hA hd hl ht
    cases htr with
    | @env _ σ' _ _ _ _ _ c p hO hV hrd htr =>
    have hd' := (hO.discipline hd).2.1
    have hl' := OtherStepP.laid hO hd hl
    have ht' := hO.1.tokens hl ht
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO.mine_eq]; exact hA.mine, by rw [hO.mineTok_eq]; exact hA.mineTok,
        fun b hb => (OtherStepP.tok_mem hO ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (OtherStepP.tok_mem hO ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    exact ih (hI c p σ' hO hV hrd hd' hl' ht') htr hA' hd' hl' ht'
  | @mark s u w reqs V rd evs _ _ _ _ _ _ ih =>
    intro σ τ hI htr hA hd hl ht
    cases htr with
    | @mark _ σ' _ _ _ _ _ _ _ hS hV hrd htr =>
    obtain ⟨c, p, hr⟩ := MarkSegmentP.grun hS
    have hd' := (hr.callMutP hd hQ₀ hM).1
    have hl' := hr.laidMutP hd hQ₀ hM hl
    have ht' := hr.tokensMutP hd hQ₀ hM hl ht
    exact ih (hI.2.2 σ' hS hV hrd hd' hl' ht') htr (MarkSegmentP.at hS hA hV hrd) hd' hl' ht'
  | @refSwap s t u k x evs hs _ ih =>
    intro σ τ hI htr hA hd hl ht
    have hgo : ∀ {c p : Nat → Nat},
        GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) →
        ILiftTraceP A Ψ Q₀ Q Pw hf (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ → _ := fun hr htr => by
      have hd' := (hr.callMutP hd hQ₀ hM).1
      have hl' := hr.laidMutP hd hQ₀ hM hl
      have ht' := hr.tokensMutP hd hQ₀ hM hl ht
      obtain ⟨e1, e2⟩ := hs.lists
      exact ih (hI.2.2.2.2.2.2 hd' hl' ht') htr (hA.liftIn_same e1 e2) hd' hl' ht'
    cases htr with
    | refSwap hst _ htr => exact hgo (.own (.refx hst) (.done _)) htr
    | refSwapUpd hst _ htr => exact hgo (.own hst.ownStepM (.done _)) htr

/-- **What the lift asks holds at the end of every lifted run**: from a
run state at the run's first call state, of the discipline at `Q`, laid
out, with well-formed tokens, under what the lift asks (`ILifts`), the
call's own steps protecting `Q₀` (the rest of `Q` held by the caller's
frame, `hM`), every lifted run of the observation (`ILiftTrace`) ends at
a state at the run's last call state where `Fin` holds: the discipline,
the layout and the tokens carried along each part (`GRun.callMut`,
`GRun.laidMut`, `GRun.tokensMut`, `OtherStep.discipline`,
`OtherStep.laid`, `EnvStep.tokens`), the tokens' places too
(`RunState.At.liftIn_next`, `OtherStep.tok_mem`). -/
theorem ILifts.fin (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    ∀ {σ τ : RunState}, ILifts A Ψ Q₀ Q hf G Fin σ s evs → ILiftTrace A Ψ Q₀ Q hf σ s evs τ →
      σ.At s → Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → τ.At u ∧ Fin τ u :=
  fun x0 x1 x2 x3 x4 x5 => ILiftsP.fin hQ₀ hM h x0 x1 x2 x3 x4 x5

/-- **Along the other threads' steps an observation takes, it has a
lifted run**: each operation lifted where it runs (`CallStep.liftOwnIn`,
from the state as its own lift, `RunState.At.eq_liftIn`), each other
threads' event the step `IEnvSteps` names.
At a general run index `P`; `ILifts.trace` is its instance at `P = ⊥`. -/
theorem ILiftsP.trace {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    ∀ {σ : RunState}, ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs → IEnvStepsP A Ψ Q₀ Q Pw hf σ s evs → σ.At s →
      DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK → ∃ τ, ILiftTraceP A Ψ Q₀ Q Pw hf σ s evs τ := by
  induction h with
  | nil s => exact fun _ _ _ _ _ _ => ⟨_, .nil _ _⟩
  | @own s t u evs hs _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨hidle, hdom, hk⟩ := hI
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
    obtain ⟨K₂, hS, c, p, hr⟩ := CallStep.liftOwnInP (Q := Q₀) (hf := hf) (κ := σ) (K := [])
      hidle hA.raw hA.resv hA.nodup hs (by rw [e]; exact hd.mono hQ₀) (by rw [e]; exact hl) ht₀
      (by rw [e]; exact hdom)
    have hr₀ := hr (Qm := Q) (env := fun _ _ _ _ => False)
    rw [e, List.nil_append] at hr₀
    have hr' := hr₀.mono (env' := OtherStepP A Ψ Q Pw hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
    have hd₁ := (hr'.callMutP hd hQ₀ hM).1
    have hl₁ := hr'.laidMutP hd hQ₀ hM hl
    have ht₁ := hr'.tokensMutP hd hQ₀ hM hl ht
    obtain ⟨τ, htr⟩ := ih (hk K₂ hS hd₁ hl₁ ht₁) (hE K₂ hS hd₁ hl₁ ht₁) (hA.liftIn_next hnd) hd₁ hl₁ ht₁
    exact ⟨τ, .own hS hr₀ htr⟩
  | @env s u V rd evs _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨c, p, σ', hO, hV, hrd, hE'⟩ := hE
    have hd' := (hO.discipline hd).2.1
    have hl' := OtherStepP.laid hO hd hl
    have ht' := hO.1.tokens hl ht
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO.mine_eq]; exact hA.mine, by rw [hO.mineTok_eq]; exact hA.mineTok,
        fun b hb => (OtherStepP.tok_mem hO ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (OtherStepP.tok_mem hO ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    obtain ⟨τ, htr⟩ := ih (hI c p σ' hO hV hrd hd' hl' ht') (hE' hd' hl' ht') hA' hd' hl' ht'
    exact ⟨τ, .env hO hV hrd htr⟩
  | @mark s u w reqs V rd evs _ _ _ _ _ _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨σ', hS, hV, hrd, hE'⟩ := hE
    obtain ⟨c, p, hr⟩ := MarkSegmentP.grun hS
    have hd' := (hr.callMutP hd hQ₀ hM).1
    have hl' := hr.laidMutP hd hQ₀ hM hl
    have ht' := hr.tokensMutP hd hQ₀ hM hl ht
    obtain ⟨τ, htr⟩ := ih (hI.2.2 σ' hS hV hrd hd' hl' ht') (hE' hd' hl' ht') (MarkSegmentP.at hS hA hV hrd) hd' hl' ht'
    exact ⟨τ, .mark hS hV hrd htr⟩
  | @refSwap s t u k x evs hs _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨hidle, hnQ, hnD, hst, hreach, hdom, hk⟩ := hI
    have hgo : ∀ {c p : Nat → Nat},
        GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) →
        ∃ τ, ILiftTraceP A Ψ Q₀ Q Pw hf (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ := fun hr => by
      have hd' := (hr.callMutP hd hQ₀ hM).1
      have hl' := hr.laidMutP hd hQ₀ hM hl
      have ht' := hr.tokensMutP hd hQ₀ hM hl ht
      obtain ⟨e1, e2⟩ := hs.lists
      exact ih (hk hd' hl' ht') (hE hd' hl' ht') (hA.liftIn_same e1 e2) hd' hl' ht'
    obtain ⟨o, b, ho, hb⟩ := hs.heap
    rw [← hA.view] at ho
    rcases Int.lt_or_le 0 o.1.rc with hrc' | hrc
    · -- the single-threaded path: the call's own in-place store into the ref (`OwnRefUpd`)
      obtain ⟨hauth, hkeep⟩ := (hdom o b ho hb).2 hrc'
      obtain ⟨c, p, o', hupd, hwk⟩ := hs.ownRefUpdP hA hd hidle hnQ hnD hst hreach ho hrc'
        (fun b' hb' => by
          have e : b = b' := congrArg Prod.snd (Option.some.inj (hb.symm.trans hb'))
          subst e; exact hauth) hkeep
      obtain ⟨τ, htr⟩ := hgo (.own hupd.ownStepM (.done _))
      exact ⟨τ, .refSwapUpd hupd hwk htr⟩
    · -- the atomic path: the call's own exchange of the ref (`OwnRefx`)
      have hok : ∀ o' b', σ.g.V.heap x = some o' → t.view.heap x = some (o'.1, b') →
          RefSwapOK Ψ Q hf (fun y => b'.refs.count y) σ.g x o' b' := fun o' b' ho' hb' => by
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        exact ((hdom o b' ho hb').1 hrc).1
      obtain ⟨o', b', hstep, hwk⟩ :=
        hs.ownStepPutP hA hd hl hidle hnQ hnD hst hreach hok ((hdom o b ho hb).1 hrc).2
      obtain ⟨τ, htr⟩ := hgo (.own (.refx hstep) (.done _))
      exact ⟨τ, .refSwap hstep hwk htr⟩

/-- **Along the other threads' steps an observation takes, it has a
lifted run**: each operation lifted where it runs (`CallStep.liftOwnIn`,
from the state as its own lift, `RunState.At.eq_liftIn`), each other
threads' event the step `IEnvSteps` names. -/
theorem ILifts.trace (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    ∀ {σ : RunState}, ILifts A Ψ Q₀ Q hf G Fin σ s evs → IEnvSteps A Ψ Q₀ Q hf σ s evs → σ.At s →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → ∃ τ, ILiftTrace A Ψ Q₀ Q hf σ s evs τ :=
  fun x0 x1 x2 x3 x4 x5 => ILiftsP.trace hQ₀ hM h x0 x1 x2 x3 x4 x5

/-- **A lifted run of an observation of the call's operations alone, its
own steps an idle call's** (`ILifts.trace` at such an observation): each
operation lifted where it runs (`CallStep.liftOwnInIdle`), so the run
from `σ` to the lifted run's end has no other threads' step and each of
its own steps is from and to a state at which the call's own marking is
idle. At a general run index `P`; `ILifts.traceIdle` is its instance at `P = ⊥`. -/
theorem ILiftsP.traceIdle {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    ∀ {tr : List CallState} {s u : CallState}, IRun E G s (tr.map .own) u →
    ∀ {σ : RunState}, ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s (tr.map .own) → σ.At s →
      DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK →
      ∃ τ, ILiftTraceP A Ψ Q₀ Q Pw hf σ s (tr.map .own) τ ∧ ∃ c p,
        GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
          (fun _ _ _ _ => False) c p σ τ
  | [], _, _, _, σ, _, _, _, _, _ => ⟨σ, .nil _ _, _, _, .done σ⟩
  | _ :: _, s, _, h, σ, hI, hA, hd, hl, ht => by
    cases h with
    | own hs hrest =>
      obtain ⟨hidle, hdom, hk⟩ := hI
      have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
      have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
      obtain ⟨K₂, hS, c, p, hr⟩ := CallStep.liftOwnInIdleP (Q := Q₀) (hf := hf) (κ := σ) (K := [])
        hidle hA.raw hA.resv hA.nodup hs (by rw [e]; exact hd.mono hQ₀) (by rw [e]; exact hl) ht₀
        (by rw [e]; exact hdom)
      have hr₀ := hr (Qm := Q) (env := fun _ _ _ _ => False)
      rw [e, List.nil_append] at hr₀
      have hr' := hr₀.ofIdle.mono (env' := OtherStepP A Ψ Q Pw hf) (fun _ _ _ _ h => h)
        fun _ _ _ _ h => h.elim
      have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
      have hd₁ := (hr'.callMutP hd hQ₀ hM).1
      have hl₁ := hr'.laidMutP hd hQ₀ hM hl
      have ht₁ := hr'.tokensMutP hd hQ₀ hM hl ht
      obtain ⟨τ, htr, c', p', hrun⟩ :=
        ILiftsP.traceIdle hQ₀ hM hrest (hk K₂ hS hd₁ hl₁ ht₁) (hA.liftIn_next hnd) hd₁ hl₁ ht₁
      exact ⟨τ, .own hS hr₀.ofIdle htr, _, _, hr₀.append hrun⟩

/-- **A lifted run of an observation of the call's operations alone, its
own steps an idle call's** (`ILifts.trace` at such an observation): each
operation lifted where it runs (`CallStep.liftOwnInIdle`), so the run
from `σ` to the lifted run's end has no other threads' step and each of
its own steps is from and to a state at which the call's own marking is
idle. -/
theorem ILifts.traceIdle (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    ∀ {tr : List CallState} {s u : CallState}, IRun E G s (tr.map .own) u →
    ∀ {σ : RunState}, ILifts A Ψ Q₀ Q hf G Fin σ s (tr.map .own) → σ.At s →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK →
      ∃ τ, ILiftTrace A Ψ Q₀ Q hf σ s (tr.map .own) τ ∧ ∃ c p,
        GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
          (fun _ _ _ _ => False) c p σ τ
  | _, _, _, x0, _, x1, x2, x3, x4, x5 => ILiftsP.traceIdle hQ₀ hM x0 x1 x2 x3 x4 x5

/-- **A call's run among other threads is a run of its own steps and
the other threads'**: along the other threads' steps the observation
takes (`IEnvSteps`), a lifted run exists (`ILifts.trace`), it is a run
of own and other steps (`ILiftTrace.grun`), and it ends at a state at
the run's last call state where `Fin` holds (`ILifts.fin`).
At a general run index `P`; `ILifts.run` is its instance at `P = ⊥`. -/
theorem ILiftsP.run {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u)
    {σ : RunState} (hI : ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs) (hE : IEnvStepsP A Ψ Q₀ Q Pw hf σ s evs)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK) :
    ∃ c p τ, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ τ ∧ τ.At u ∧ Fin τ u := by
  obtain ⟨τ, htr⟩ := ILiftsP.trace hQ₀ hM h hI hE hA hd hl ht
  obtain ⟨c, p, hr⟩ := htr.grun
  exact ⟨c, p, τ, hr, ILiftsP.fin hQ₀ hM h hI htr hA hd hl ht⟩

/-- **A call's run among other threads is a run of its own steps and
the other threads'**: along the other threads' steps the observation
takes (`IEnvSteps`), a lifted run exists (`ILifts.trace`), it is a run
of own and other steps (`ILiftTrace.grun`), and it ends at a state at
the run's last call state where `Fin` holds (`ILifts.fin`). -/
theorem ILifts.run (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u)
    {σ : RunState} (hI : ILifts A Ψ Q₀ Q hf G Fin σ s evs) (hE : IEnvSteps A Ψ Q₀ Q hf σ s evs)
    (hA : σ.At s) (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK) :
    ∃ c p τ, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ τ ∧ τ.At u ∧ Fin τ u :=
  ILiftsP.run hQ₀ hM h hI hE hA hd hl ht

end Run

/-! ## The sequential case -/

section Seq

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {G : Nat → Prop}
  {Fin : RunState → CallState → Prop}

/-- **A legal run meets what the lift asks, from the entry's conditions
carried to the state where it starts**, as `LegalRun.liftOwn` lifts
it: each operation's domain from them (`LiftStepOK.of_entry`), the
lifted next state the lift `RunState.lift` gives
(`CallStep.tokNext_app`, `RunState.liftIn_liftIn`), and the conditions
carried to it (`CallStep.callGlobal`, `CallReads.next`,
`CallStep.readsLaid`, `CallStep.keep_persistent`). -/
theorem LegalRun.iLifts (hQ₀ : ∀ a, Q₀ a → Q a) (hidle : κ.g.CallIdle)
    {s u : CallState} {tr : List CallState} (h : LegalRun E G s tr u) :
    ∀ {K : List InFlight}, Discipline Q hf (κ.lift K s) → (κ.lift K s).g.TokensOK →
      CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K →
      CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s → s.ReadsLaid A G [] →
      (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) →
      (∀ c, s.Reads G c → Q₀ c → ∀ o, s.view.heap c = some o → o.1.rc = 0) →
      (∀ K', TraceSkips s tr K' → Fin (κ.lift (K ++ K') u) u) →
      ILifts A Ψ Q₀ Q hf G Fin (κ.lift K s) s (tr.map .own) := by
  induction h with
  | refl s =>
    intro K _ _ _ _ _ _ _ hF
    have := hF [] (.nil s); rw [List.append_nil] at this; exact this
  | @step s t tr u hs _ ih =>
    intro K hd ht hC hR hW hroots hP hF
    refine ⟨hidle, LiftStepOK.of_entry hC hR hW hroots hP, fun K₁ hk₁ hd₁ _ ht₁ => ?_⟩
    obtain ⟨e1, e2⟩ := CallStep.tokNext_app hs ht
    have e : (κ.lift K s).liftIn K₁ t (tokNext s.raw t.raw (κ.lift K s).g.raw)
        (tokNext s.resv t.resv (κ.lift K s).g.resv) = κ.lift (K ++ K₁) t := by
      show (κ.liftIn K s _ _).liftIn K₁ t (tokNext s.raw t.raw (s.raw ++ κ.g.raw))
        (tokNext s.resv t.resv (s.resv ++ κ.g.resv)) = _
      rw [e1, e2, RunState.liftIn_liftIn]; rfl
    rw [e] at hd₁ ht₁ ⊢
    have hd₀ := hd.mono hQ₀
    obtain ⟨Kc, -, hC', hb⟩ := hs.callGlobal (G := G) (fun _ h => h)
      (StepLedgerOK.of_entry hd₀ hC hR hroots) hC
    have hC₁ : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D t (K ++ K₁) :=
      { hC' with
        inv := hd₁.inv
        skips := UntrackedSkips.append (fun x hx => hC'.skips x (List.mem_append_left _ hx))
          (hk₁.untracked fun c o ho => (hC.objs c o ho).1) }
    have hkeep := fun {c o} (hc : s.view.heap c = some o) (h0 : o.1.rc = 0) =>
      hs.keep_persistent hC hc h0
    refine ih hd₁ ht₁ hC₁ (CallReads.next hC (fun _ => Nat.le_refl _) hR hb (hs.keeps hC)) (hs.readsLaid hW hC hb)
      (fun g hg => (hroots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ => ⟨hkeep ho h0, hD⟩)
      (fun x hx hq o' ho' => by
        rcases hb.1 x hx with hx' | hn
        · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd₀.present x hq)
          obtain ⟨o'', ho'', h0⟩ := hkeep ho (hP x hx' hq o ho)
          rw [ho'] at ho''; cases ho''; exact h0
        · have := hd₀.present x hq
          simp only [RunState.lift, RunState.liftIn] at this; rw [hn] at this; cases this)
      (fun K' hK' => ?_)
    have := hF (K₁ ++ K') (.cons hk₁ hK')
    rwa [← List.append_assoc] at this

/-- **A legal run from the call's entry meets what the lift asks**: from
`κ`, in the discipline, laid out, with well-formed tokens, the call's
own marking idle, holding the arguments' references and no storage
token, under the entry's conditions (`LiftEntry`, at `Q₀`) when the run
has an operation, with `Fin` at each lifted last state (the ledger
`κ`'s followed by the run's skips), as `LegalRun.liftOwn_entry`. -/
theorem LegalRun.iLifts_entry {xs : List Nat} {tr : List CallState} {u : CallState}
    (hQ₀ : ∀ a, Q₀ a → Q a) (h : LegalRun E G (CallState.entry xs κ.g.V κ.g.rd) tr u)
    (hd : Discipline Q hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (he : tr ≠ [] → LiftEntry A Q₀ hf G κ xs)
    (hF : ∀ K, TraceSkips (CallState.entry xs κ.g.V κ.g.rd) tr K → Fin (κ.lift K u) u) :
    ILifts A Ψ Q₀ Q hf G Fin κ (CallState.entry xs κ.g.V κ.g.rd) (tr.map .own) := by
  have hle : ∀ q, κ.mine q ≤ κ.g.held q := fun q => by have := hd.held_ge q; omega
  have he₀ : κ.lift [] (CallState.entry xs κ.g.V κ.g.rd) = κ := RunState.lift_entry hm hle hmt
  cases tr with
  | nil =>
    cases h
    have := hF [] (.nil _); rw [he₀] at this; exact this
  | cons t tr =>
  have he := he (List.cons_ne_nil t tr)
  have hd₀ := hd.mono hQ₀
  have hR := he.reads
  have hW : (CallState.entry xs κ.g.V κ.g.rd).ReadsLaid A G [] := by
    refine ⟨⟨fun a => a ∈ κ.g.D ∨ ¬ Visible hf κ a, hl, fun c o hc _ hx => ?_⟩, he.storage,
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨hca, hcD⟩ := CallState.Reads.callAccessible_of_discipline hd₀ rfl
      (fun q hq => hq.elim (fun h => .inl (by simp only [CallState.entry, ← hm] at h; omega))
        fun h => (he.roots q h).imp (fun h => by omega) id) hc
    exact hx.elim hcD fun hv => hv hca.visible
  have hC : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D
      (CallState.entry xs κ.g.V κ.g.rd) [] := by
    refine CallGlobal.entry ?_ (UntrackedSkips.nil _) fun c o ho =>
      ⟨he.ranges c o ho, by have := (hl.1.ok ho).2; omega⟩
    have hi := hd.inv
    rw [List.append_nil]
    refine GlobalInv.congr_held hi fun q => ?_
    rw [← hm]; have := hle q; omega
  have := h.iLifts (Ψ := Ψ) (Q := Q) (hf := hf) (κ := κ) (Fin := Fin) hQ₀ hidle (K := [])
    (by rw [he₀]; exact hd) (by rw [he₀]; exact ht) hC hR hW he.roots he.protect
    (fun K' hK' => by rw [List.nil_append]; exact hF K' hK')
  rw [he₀] at this
  exact this

end Seq

/-! ## The lift among other threads' changes, restarting after each -/

section Restart

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {G : Nat → Prop}
  {Fin : RunState → CallState → Prop}

/-- **The ledger premise at a run state at the call's state**
(`RunState.At`), from the discipline there: `Discipline.callReads_at`
with no skip, the run state its own anchor, so a run restarted after
another thread's step takes its premise from the state that step left
(`OtherStep.discipline`), with no premise but the globals' roots.
At a general run index `P`; `Discipline.callReads_of_at` is its instance at `P = ⊥`. -/
theorem DisciplineP.callReads_of_at {Pw : Nat → Prop} {σ : RunState} {s : CallState} (hd : DisciplineP Q Pw hf σ)
    (ha : σ.At s)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, σ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D) :
    CallReads G (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D s :=
  hd.callReads_at (K := []) (List.append_nil _).symm ha.view.symm ha.mine.symm hroots

/-- **The ledger premise at a run state at the call's state**
(`RunState.At`), from the discipline there: `Discipline.callReads_at`
with no skip, the run state its own anchor, so a run restarted after
another thread's step takes its premise from the state that step left
(`OtherStep.discipline`), with no premise but the globals' roots. -/
theorem Discipline.callReads_of_at {σ : RunState} {s : CallState} (hd : Discipline Q hf σ)
    (ha : σ.At s)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, σ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D) :
    CallReads G (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D s :=
  DisciplineP.callReads_of_at hd ha hroots

/-- **The lift's conditions at a run state at the call's state**
(trusted, docs/TRUST.md), `LiftEntry`'s at any state of the call's,
the base the threads' references outside the call
(`σ.g.held - σ.mine`): the ledger premise (`CallReads`, from
`Discipline.callReads_of_at`), every object at a tracked count reached
by owning-or-not heap edges from what the call holds or from its
globals allocator-backed and packable (`DropStorage`), its
globals rooted (held by the caller's frame, or persistent and off the
deletion list), what it reads in `Q` at count 0, and every count in
range. -/
structure LiftAt (Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop) (σ : RunState) (s : CallState) :
    Prop where
  reads : CallReads G (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D s
  storage : DropStorage s.view (fun q => 0 < s.held q ∨ G q)
  roots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D
  protect : ∀ c, s.Reads G c → Q c → ∀ o, s.view.heap c = some o → o.1.rc = 0
  ranges : ∀ c o, s.view.heap c = some o → RcRange o.1.rc

/-- The entry's conditions are the lift's at the entry state. -/
theorem LiftEntry.liftAt {κ : RunState} {xs : List Nat} (h : LiftEntry A Q hf G κ xs) :
    LiftAt Q hf G κ (CallState.entry xs κ.g.V κ.g.rd) :=
  ⟨h.reads, h.storage, h.roots, h.protect, h.ranges⟩

/-- **What the lift asks after each other threads' change, and at the
end** (trusted, docs/TRUST.md), from the run state `σ` the call state
`s` lifts to, through the events `evs`, as `ILifts` recurses: nothing
of an operation but the rest, at the lift of `σ` to its next state, for
each record of skips it may leave; after an other threads' event, for
every step of theirs (`OtherStep`, at `Q`) from `σ` to a state at its
view and bytes, the rest, and, when the next event is an operation of
the call's, the lift's conditions there (`LiftAt`, at `Q₀`; asked only
when the next event is an `own` one); `Fin` at the end. Each asked only of a state of the discipline at
`Q`, laid out, with well-formed tokens, and after an other threads'
step, at the call's state (`RunState.At`, which the step keeps). The `own` operations' domains are not
asked: `IRun.iLifts` derives them from these. A mark (SC-1) is restarted
as an other threads' event is, at the end of every mark segment
(`MarkSegment`) leaving its view and bytes (the call's marking idle at
its start is `IRun.iLifts`' premise, carried along the run). A ref
exchange asks the clauses of the lift's domain for it that the
contract's `RefSwapEffect` does not give: the ref outside `Q₀` (a
persistent ref, at count 0, which `LiftAt.protect` admits in `Q₀`, is on
the atomic path too) and `RefSwapDom` at `Q` and the receiver's
references `s.held` (on the atomic path, `rc ≤ 0`, a stuck
single-threaded count included, `RefSwapOK`, its caller and policy
clauses the client's, and, for a put, no get window open on the ref,
`RefSwapEffect.ownStepPut`, `k = .put → …`, so of a swap or take it asks
nothing; on the single-threaded path the store's authority and
`UpdateKeeps`); and the call's globals rooted, from which
`IRun.iLifts` derives the rest (the ref reached by the call, off the
deletion list, with no `stale` slot, `CallState.Reads.callAccessible_of_discipline`);
the rest restarted at its lifted next state. At a write permission `P` (SC-2), as `ILiftsP`; `IRestarts` is the instance at `P = ⊥`. -/
def IRestartsP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop
  | σ, s, [] => Fin σ s
  | σ, s, .own t :: evs => ∀ K₂, CallStepSkips s t K₂ →
      DisciplineP Q P hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
      IRestartsP A Ψ Q₀ Q P hf G Fin
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∀ c p σ', OtherStepP A Ψ Q P hf c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      DisciplineP Q P hf σ' → σ'.Laid A hf → σ'.g.TokensOK → σ'.At (s.withView V rd) →
        (∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ' (s.withView V rd)) ∧
          IRestartsP A Ψ Q₀ Q P hf G Fin σ' (s.withView V rd) evs
  | σ, s, .mark w reqs V rd :: evs => MarkDom Q₀ σ.g.V.heap w ∧
      ∀ τ, MarkSegmentP A Ψ Q₀ Q P hf w reqs σ τ → τ.g.V = V → τ.g.rd = rd →
        DisciplineP Q P hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At (s.withView V rd) →
          (∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G τ (s.withView V rd)) ∧
            IRestartsP A Ψ Q₀ Q P hf G Fin τ (s.withView V rd) evs
  | σ, s, .refSwap k x t :: evs => ¬ Q₀ x ∧
      (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D) ∧
      RefSwapDom Ψ Q hf s.held σ k x t ∧
      (DisciplineP Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) → (σ.liftIn [] t σ.g.raw σ.g.resv).Laid A hf →
        (σ.liftIn [] t σ.g.raw σ.g.resv).g.TokensOK → (σ.liftIn [] t σ.g.raw σ.g.resv).At t →
          (∀ t' evs', evs = .own t' :: evs' → LiftAt Q₀ hf G (σ.liftIn [] t σ.g.raw σ.g.resv) t) ∧
            IRestartsP A Ψ Q₀ Q P hf G Fin (σ.liftIn [] t σ.g.raw σ.g.resv) t evs)

/-- `IRestartsP` with no slot of an object of `Q` written by the other threads (`P = ⊥`). -/
abbrev IRestarts (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop :=
  IRestartsP A Ψ Q₀ Q (fun _ => False) hf G Fin

/-- **The call's global invariant at a run state at its state**, no
skip recorded yet: the discipline's global invariant, the call's
tokens' blocks pending, apart and free (`RunState.Laid`,
`GState.TokensOK`), the counts in range.
At a general run index `P`; `CallGlobal.of_at` is its instance at `P = ⊥`. -/
theorem CallGlobal.of_atP {Pw : Nat → Prop} {σ : RunState} {s : CallState} (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (ha : σ.At s) (hr : ∀ c o, s.view.heap c = some o → RcRange o.1.rc) :
    CallGlobal (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D s [] := by
  have hle : ∀ q, σ.mine q ≤ σ.g.held q := fun q => by have := hd.held_ge q; omega
  have hpend : ∀ b ∈ s.raw ++ s.resv, b ∈ s.view.pending := fun b hb => by
    rw [← ha.view]
    refine ht.2.1 b ?_
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (ha.raw b hb)
    · exact List.mem_append_right _ (ha.resv b hb)
  have hlv : s.view.LaidOff A (fun a => a ∈ σ.g.D ∨ ¬ Visible hf σ a) σ.g.rd := ha.view ▸ hl
  have hnd := List.nodup_append.mp ha.nodup
  refine ⟨?_, UntrackedSkips.nil _, fun c o ho => ⟨hr c o ho, by have := (hlv.1.ok ho).2; omega⟩,
    fun b hb => hpend b (List.mem_append_left _ hb),
    fun b hb => (hlv.2.2.1 b (hpend b (List.mem_append_left _ hb))).1,
    fun b hb => ?_, ?_, fun b hb => hpend b (List.mem_append_right _ hb), hnd.2.1,
    fun b hb hb' => hnd.2.2 b hb' b hb rfl⟩
  · rw [List.append_nil, ← ha.view]
    refine GlobalInv.congr_held hd.inv fun q => ?_
    rw [← ha.mine]; have := hle q; omega
  · cases e : s.view.heap b.1 with
    | none => rfl
    | some o =>
      have hp := hlv.2.2.1 b (hpend b (List.mem_append_left _ hb))
      have := hp.2.2.1 b.1 o e
      have := (hlv.1.ok e).2
      omega
  · refine List.pairwise_map.mpr (hnd.1.imp_of_mem fun {b c} hb hc hne e => ?_)
    have hb' := hlv.2.2.1 b (hpend b (List.mem_append_left _ hb))
    have hc' := hlv.2.2.1 c (hpend c (List.mem_append_left _ hc))
    have := hb'.2.2.2 c (hpend c (List.mem_append_left _ hc)) (Ne.symm hne)
    omega

/-- **The call's global invariant at a run state at its state**, no
skip recorded yet: the discipline's global invariant, the call's
tokens' blocks pending, apart and free (`RunState.Laid`,
`GState.TokensOK`), the counts in range. -/
theorem CallGlobal.of_at {σ : RunState} {s : CallState} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (ha : σ.At s) (hr : ∀ c o, s.view.heap c = some o → RcRange o.1.rc) :
    CallGlobal (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D s [] :=
  CallGlobal.of_atP hd hl ht ha hr

/-- What the call reads at a run state at its state is laid out, from
the lift's conditions there (`LiftAt`), its raw blocks packable.
At a general run index `P`; `LiftAt.readsLaid` is its instance at `P = ⊥`. -/
theorem LiftAt.readsLaidP {Pw : Nat → Prop} {σ : RunState} {s : CallState} (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (ha : σ.At s) (h : LiftAt Q₀ hf G σ s) (hpk : ∀ b ∈ s.raw, Packable b.1) :
    s.ReadsLaid A G [] := by
  refine ⟨⟨fun a => a ∈ σ.g.D ∨ ¬ Visible hf σ a, by rw [← ha.view, ← ha.bytes]; exact hl,
    fun c o hc _ hx => ?_⟩, h.storage, hpk, fun _ h => by cases h⟩
  obtain ⟨hca, hcD⟩ := CallState.Reads.callAccessible_of_disciplineP hd (by rw [ha.view])
    (fun q hq => hq.elim (fun h => .inl (by rw [← ha.mine] at h; omega))
      fun h' => (h.roots q h').imp (fun h => by omega) fun h => by rw [ha.view]; exact h) hc
  exact hx.elim hcD fun hv => hv hca.visible

/-- What the call reads at a run state at its state is laid out, from
the lift's conditions there (`LiftAt`), its raw blocks packable. -/
theorem LiftAt.readsLaid {σ : RunState} {s : CallState} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ha : σ.At s) (h : LiftAt Q₀ hf G σ s) (hpk : ∀ b ∈ s.raw, Packable b.1) :
    s.ReadsLaid A G [] :=
  LiftAt.readsLaidP hd hl ha h hpk

/-- **A run among other threads' changes meets what the lift asks**,
from a lift `κ.liftIn K s R Rv` of its state `s` under the lift's
conditions carried there (as `LegalRun.iLifts`): each operation's
domain from them (`LiftStepOK.of_entry`), the conditions carried to its
lifted next state (`CallStep.callGlobal`, `CallReads.next`,
`CallStep.readsLaid`, `CallStep.keep_persistent`); after an other
threads' change, restarted at the state their step leaves, its own
anchor with no skip (`RunState.At.eq_liftIn`), its global invariant
from the discipline and the layout (`CallGlobal.of_at`), the rest of
the conditions what `IRestarts` asks there.
At a general run index `P`; `IRun.iLifts_in` is its instance at `P = ⊥`. -/
theorem IRun.iLifts_inP {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) :
    ∀ {κ : RunState} {K : List InFlight} {R Rv : List (Nat × Nat)},
      ((∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → κ.g.CallIdle) →
      (κ.liftIn K s R Rv).At s → DisciplineP Q Pw hf (κ.liftIn K s R Rv) →
      (κ.liftIn K s R Rv).g.TokensOK → ((∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1) →
      (∀ t evs', evs = .own t :: evs' →
        CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K ∧
        CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s ∧ s.ReadsLaid A G [] ∧
        (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) ∧
        (∀ c, s.Reads G c → Q₀ c → ∀ o, s.view.heap c = some o → o.1.rc = 0)) →
      IRestartsP A Ψ Q₀ Q Pw hf G Fin (κ.liftIn K s R Rv) s evs →
      ILiftsP A Ψ Q₀ Q Pw hf G Fin (κ.liftIn K s R Rv) s evs := by
  induction h with
  | nil s => intro κ K R Rv _ _ _ _ _ _ hI; exact hI
  | @own s t u evs hs _ ih =>
    intro κ K R Rv hidle hA hd ht _ hB hI
    obtain ⟨hC, hR, hW, hroots, hP⟩ := hB t evs rfl
    have hidle := hidle ⟨.own t, List.mem_cons_self, fun _ _ h => nomatch h⟩
    refine ⟨hidle, LiftStepOK.of_entry hC hR hW hroots hP, fun K₁ hk₁ hd₁ hl₁ ht₁ => ?_⟩
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht
    have hA₁ := hA.liftIn_next (K₂ := K₁) hnd
    have hI₁ := hI K₁ hk₁ hd₁ hl₁ ht₁
    have e : (κ.liftIn K s R Rv).liftIn K₁ t (tokNext s.raw t.raw (κ.liftIn K s R Rv).g.raw)
        (tokNext s.resv t.resv (κ.liftIn K s R Rv).g.resv) =
        κ.liftIn (K ++ K₁) t (tokNext s.raw t.raw R) (tokNext s.resv t.resv Rv) :=
      RunState.liftIn_liftIn _ _ _ _ _ _ _ _ _
    rw [e] at hd₁ ht₁ hA₁ hI₁ ⊢
    have hd₀ := hd.mono hQ₀
    obtain ⟨Kc, -, hC', hb⟩ := hs.callGlobal (G := G) (fun _ h => h)
      (StepLedgerOK.of_entryP hd₀ hC hR hroots) hC
    have hC₁ : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D t (K ++ K₁) :=
      { hC' with
        inv := hd₁.inv
        skips := UntrackedSkips.append (fun x hx => hC'.skips x (List.mem_append_left _ hx))
          (hk₁.untracked fun c o ho => (hC.objs c o ho).1) }
    have hkeep := fun {c o} (hc : s.view.heap c = some o) (h0 : o.1.rc = 0) =>
      hs.keep_persistent hC hc h0
    have hW₁ := hs.readsLaid hW hC hb
    refine ih (fun _ => hidle) hA₁ hd₁ ht₁ (fun _ => hW₁.raw_packable) (fun _ _ _ =>
      ⟨hC₁, CallReads.next hC (fun _ => Nat.le_refl _) hR hb (hs.keeps hC), hW₁,
        fun g hg => (hroots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ => ⟨hkeep ho h0, hD⟩,
        (fun x hx hq o' ho' => by
          rcases hb.1 x hx with hx' | hn
          · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd₀.present x hq)
            obtain ⟨o'', ho'', h0⟩ := hkeep ho (hP x hx' hq o ho)
            rw [ho'] at ho''; cases ho''; exact h0
          · have := hd₀.present x hq
            simp only [RunState.liftIn] at this; rw [hn] at this; cases this)⟩) hI₁
  | @env s u V rd evs _ ih =>
    intro κ K R Rv hidle hA hd ht hpk _ hI c p σ' hO hV hrd hd' hl' ht'
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO.mine_eq]; exact hA.mine, by rw [hO.mineTok_eq]; exact hA.mineTok,
        fun b hb => (OtherStepP.tok_mem hO ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (OtherStepP.tok_mem hO ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    obtain ⟨hLA, hI'⟩ := hI c p σ' hO hV hrd hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ'.g.CallIdle := fun ⟨e, he, hne⟩ =>
      GState.callIdle_of_filter (by
        rw [hO.callMarks]
        exact List.filter_eq_nil_iff.mpr fun r hr => by
          simp [hidle ⟨e, List.mem_cons_of_mem _ he, hne⟩ r hr])
    have hpk' : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ (s.withView V rd).raw, Packable b.1 :=
      fun ⟨t, ht⟩ => hpk ⟨t, List.mem_cons_of_mem _ ht⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := σ') (K := []) (R := σ'.g.raw) (Rv := σ'.g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t evs' he =>
        have hL := hLA t evs' he
        have hpk := hpk' ⟨t, by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this
  | @mark s u w reqs V rd evs _ _ _ _ _ _ ih =>
    intro κ K R Rv hidle hA _ _ hpk _ hI
    obtain ⟨hdom, hI⟩ := hI
    refine ⟨hidle ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩, hdom, fun τ hS hV hrd hd' hl' ht' => ?_⟩
    have hA' : τ.At (s.withView V rd) := MarkSegmentP.at hS hA hV hrd
    obtain ⟨hLA, hI'⟩ := hI τ hS hV hrd hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → τ.g.CallIdle := fun _ => hS.2.1
    have hpk' : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ (s.withView V rd).raw, Packable b.1 :=
      fun ⟨t, ht⟩ => hpk ⟨t, List.mem_cons_of_mem _ ht⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := τ) (K := []) (R := τ.g.raw) (Rv := τ.g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t evs' he =>
        have hL := hLA t evs' he
        have hpk := hpk' ⟨t, by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this
  | @refSwap s t u k x evs hs _ ih =>
    intro κ K R Rv hidle₀ hA hd _ hpk _ hI
    obtain ⟨hnQ, hroots, hdom, hk⟩ := hI
    have hidle : (κ.liftIn K s R Rv).g.CallIdle :=
      hidle₀ ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩
    -- the exchanged ref is read, so reached by the call and off the deletion list
    have hrx : s.Reads G x := by obtain ⟨_, _, _, _, _, hx, -⟩ := hs; exact hx
    obtain ⟨hreach, hnD⟩ := hrx.callAccessible_of_disciplineP hd (by rw [hA.view]) (fun q hq =>
      hq.elim (fun h => .inl (by rw [hA.mine]; omega)) fun h' =>
        (hroots q h').imp (fun h => by omega) fun h => by rw [hA.view]; exact h)
    refine ⟨hidle, hnQ, hnD, hd.noStale hreach.visible, hreach, by rw [hA.mine]; exact hdom,
      fun hd' hl' ht' => ?_⟩
    obtain ⟨e1, e2⟩ := hs.lists
    have hA' := hA.liftIn_same e1 e2
    obtain ⟨hLA, hI'⟩ := hk hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) →
        ((κ.liftIn K s R Rv).liftIn [] t (κ.liftIn K s R Rv).g.raw (κ.liftIn K s R Rv).g.resv).g.CallIdle :=
      fun _ => hidle
    have hpk' : (∃ t', CallEvent.own t' ∈ evs) → ∀ b ∈ t.raw, Packable b.1 :=
      fun ⟨t', ht'⟩ => by rw [e1]; exact hpk ⟨t', List.mem_cons_of_mem _ ht'⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := (κ.liftIn K s R Rv).liftIn [] t (κ.liftIn K s R Rv).g.raw (κ.liftIn K s R Rv).g.resv)
      (K := []) (R := ((κ.liftIn K s R Rv).liftIn [] t (κ.liftIn K s R Rv).g.raw
        (κ.liftIn K s R Rv).g.resv).g.raw)
      (Rv := ((κ.liftIn K s R Rv).liftIn [] t (κ.liftIn K s R Rv).g.raw
        (κ.liftIn K s R Rv).g.resv).g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t' evs' he =>
        have hL := hLA t' evs' he
        have hpk := hpk' ⟨t', by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this

/-- **A run among other threads' changes meets what the lift asks**,
from a lift `κ.liftIn K s R Rv` of its state `s` under the lift's
conditions carried there (as `LegalRun.iLifts`): each operation's
domain from them (`LiftStepOK.of_entry`), the conditions carried to its
lifted next state (`CallStep.callGlobal`, `CallReads.next`,
`CallStep.readsLaid`, `CallStep.keep_persistent`); after an other
threads' change, restarted at the state their step leaves, its own
anchor with no skip (`RunState.At.eq_liftIn`), its global invariant
from the discipline and the layout (`CallGlobal.of_at`), the rest of
the conditions what `IRestarts` asks there. -/
theorem IRun.iLifts_in (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) :
    ∀ {κ : RunState} {K : List InFlight} {R Rv : List (Nat × Nat)},
      ((∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → κ.g.CallIdle) →
      (κ.liftIn K s R Rv).At s → Discipline Q hf (κ.liftIn K s R Rv) →
      (κ.liftIn K s R Rv).g.TokensOK → ((∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1) →
      (∀ t evs', evs = .own t :: evs' →
        CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K ∧
        CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s ∧ s.ReadsLaid A G [] ∧
        (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) ∧
        (∀ c, s.Reads G c → Q₀ c → ∀ o, s.view.heap c = some o → o.1.rc = 0)) →
      IRestarts A Ψ Q₀ Q hf G Fin (κ.liftIn K s R Rv) s evs →
      ILifts A Ψ Q₀ Q hf G Fin (κ.liftIn K s R Rv) s evs :=
  fun x0 x1 x2 x3 x4 x5 x6 => IRun.iLifts_inP hQ₀ h x0 x1 x2 x3 x4 x5 x6

/-- **A run among other threads' changes meets what the lift asks**,
for `Q₀ ⊆ Q` (what the call's own steps protect, the other threads'
steps protect too), from a run state `σ` at its first state
(`RunState.At`), of the discipline, laid out, with well-formed tokens,
the call's own marking idle when the run has an event other than the
other threads' (an operation, a mark or a ref exchange: each starts
idle, and the run keeps it so), its raw blocks packable when it has an
operation, under the lift's conditions
there (`LiftAt`, at `Q₀`, asked when the run starts with an operation)
and
what `IRestarts` asks after each other threads' change and each mark,
at each ref exchange and at the end:
`IRun.iLifts_in` from `σ`, its own anchor. These are what the lift
asks (`ILifts`), conditional on each event's other threads' steps; a
lifted run exists along the steps `IEnvSteps` names, from the caller's
frame holding the rest of `Q` (`ILifts.run`'s premises): an observed
other threads' event no step of theirs takes meets `ILifts` vacuously
and lifts to nothing. At a general run index `P`; `IRun.iLifts` is its instance at `P = ⊥`. -/
theorem IRun.iLiftsP {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) {σ : RunState} (ha : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle)
    (hL : ∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ s)
    (hpk : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1)
    (hI : IRestartsP A Ψ Q₀ Q Pw hf G Fin σ s evs) :
    ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs := by
  have e := ha.eq_liftIn fun q => by have := hd.held_ge q; omega
  have := h.iLifts_inP (Ψ := Ψ) (Fin := Fin) hQ₀ (κ := σ) (K := []) (R := σ.g.raw) (Rv := σ.g.resv) hidle
    (by rw [e]; exact ha) (by rw [e]; exact hd) (by rw [e]; exact ht) hpk (fun t evs' he =>
      have hL := hL t evs' he
      have hpk := hpk ⟨t, by rw [he]; exact List.mem_cons_self⟩
      ⟨CallGlobal.of_atP hd hl ht ha hL.ranges, hL.reads, hL.readsLaidP hd hl ha hpk, hL.roots, hL.protect⟩)
    (by rw [e]; exact hI)
  rwa [e] at this

/-- **A run among other threads' changes meets what the lift asks**,
for `Q₀ ⊆ Q` (what the call's own steps protect, the other threads'
steps protect too), from a run state `σ` at its first state
(`RunState.At`), of the discipline, laid out, with well-formed tokens,
the call's own marking idle when the run has an event other than the
other threads' (an operation, a mark or a ref exchange: each starts
idle, and the run keeps it so), its raw blocks packable when it has an
operation, under the lift's conditions
there (`LiftAt`, at `Q₀`, asked when the run starts with an operation)
and
what `IRestarts` asks after each other threads' change and each mark,
at each ref exchange and at the end:
`IRun.iLifts_in` from `σ`, its own anchor. These are what the lift
asks (`ILifts`), conditional on each event's other threads' steps; a
lifted run exists along the steps `IEnvSteps` names, from the caller's
frame holding the rest of `Q` (`ILifts.run`'s premises): an observed
other threads' event no step of theirs takes meets `ILifts` vacuously
and lifts to nothing. -/
theorem IRun.iLifts (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) {σ : RunState} (ha : σ.At s) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle)
    (hL : ∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ s)
    (hpk : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1)
    (hI : IRestarts A Ψ Q₀ Q hf G Fin σ s evs) :
    ILifts A Ψ Q₀ Q hf G Fin σ s evs :=
  IRun.iLiftsP hQ₀ h ha hd hl ht hidle hL hpk hI

/-- **A call among other threads at a run index `P`, lifted and framed**
(SC-2P, docs/TRUST.md's client assumption on a lent ref the code
exchanges): a run among other threads' changes, under `IRun.iLiftsP`'s
premises at `P` and along the other threads' steps it takes
(`IEnvStepsP`), lifts to a run of the call's own steps and the other
threads' at `P` (`ILiftsP.run`), ending at a state at the run's last call
state where `Fin` holds; on it (`GRun.callMutP_lent`) the objects of `Q₀`
outside `P` are related by a `Rely` step, each object of `Q \ Q₀` by a
`LentRun`, in `P` or not (an object-level relation: the other threads'
writes of a lent object, once shared, `SharedWrite`, are `InPlaceStep`s
of it, `SharedWrite.inPlaceStep`, so its `SharedRun` is a `LentRun`,
`SharedRun.lentRun`, not steps the call holds the references to make; a
ref the code exchanges included), and each
object of `Q₀ ∩ P` by a `SharedRun`, admitting the other threads'
writes of it. -/
theorem IRun.runMutP {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u) {σ : RunState} (ha : σ.At s)
    (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle)
    (hL : ∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ s)
    (hpk : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1)
    (hI : IRestartsP A Ψ Q₀ Q Pw hf G Fin σ s evs) (hE : IEnvStepsP A Ψ Q₀ Q Pw hf σ s evs) :
    ∃ c p τ, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ τ ∧ τ.At u ∧ Fin τ u ∧
      DisciplineP Q Pw hf τ ∧
      Rely (fun a => Q₀ a ∧ ¬ Pw a) hf σ.g.V.heap τ.g.V.heap ∧
      (∀ a, Q a → ¬ Q₀ a → ∃ o o', σ.g.V.heap a = some o ∧ τ.g.V.heap a = some o' ∧
        LentRun (hf a) o o') ∧
      (∀ a, Q₀ a → Pw a → ∃ o o', σ.g.V.heap a = some o ∧ τ.g.V.heap a = some o' ∧
        SharedRun false (hf a) o o') := by
  obtain ⟨c, p, τ, hr, hτ, hF⟩ :=
    ILiftsP.run hQ₀ hM h (h.iLiftsP hQ₀ ha hd hl ht hidle hL hpk hI) hE ha hd hl ht
  obtain ⟨h1, -, -, -, h5, h6, h8⟩ := hr.callMutP_lent hd hQ₀ hM
  exact ⟨c, p, τ, hr, hτ, hF, h1, h5, h6, h8⟩

/-- **The lifted run an application took, framed at a run index `P`**
(SC-2P): for a lifted run of the observation (`ILiftTraceP`) from a
state of the discipline at `P`, laid out, with well-formed tokens, at
the run's first call state, under what the lift asks (`ILiftsP`), the
run's end is at the run's last call state where `Fin` holds
(`ILiftsP.fin`), the lifted run is a run of the call's own steps and the
other threads' at `P` (`ILiftTraceP.grun`), and on it (`GRun.callMutP_lent`)
the objects of `Q₀` outside `P` are related by a `Rely` step, each
object of `Q \ Q₀` by a `LentRun`, and each object of `Q₀ ∩ P` by a
`SharedRun`, at that same end: the frame of the
interleaving the client selected, not of some lifted run
(`IRun.runMutP`). -/
theorem ILiftTraceP.frameMut {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) {σ τ : RunState} (hI : ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs)
    (htr : ILiftTraceP A Ψ Q₀ Q Pw hf σ s evs τ) (ha : σ.At s) (hd : DisciplineP Q Pw hf σ)
    (hl : σ.Laid A hf) (ht : σ.g.TokensOK) :
    τ.At u ∧ Fin τ u ∧ (∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ τ) ∧
      DisciplineP Q Pw hf τ ∧
      Rely (fun a => Q₀ a ∧ ¬ Pw a) hf σ.g.V.heap τ.g.V.heap ∧
      (∀ a, Q a → ¬ Q₀ a → ∃ o o', σ.g.V.heap a = some o ∧ τ.g.V.heap a = some o' ∧
        LentRun (hf a) o o') ∧
      (∀ a, Q₀ a → Pw a → ∃ o o', σ.g.V.heap a = some o ∧ τ.g.V.heap a = some o' ∧
        SharedRun false (hf a) o o') := by
  obtain ⟨hτ, hF⟩ := ILiftsP.fin hQ₀ hM h hI htr ha hd hl ht
  obtain ⟨c, p, hr⟩ := htr.grun
  obtain ⟨h1, -, -, -, h5, h6, h8⟩ := hr.callMutP_lent hd hQ₀ hM
  exact ⟨hτ, hF, ⟨c, p, hr⟩, h1, h5, h6, h8⟩

end Restart

end LeanObjectModel
