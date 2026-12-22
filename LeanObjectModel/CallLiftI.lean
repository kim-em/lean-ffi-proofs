/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallLift
public import LeanObjectModel.OwnNest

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
  among them; one no step of theirs leaves asks nothing); each
  continuation asked only of a state of the discipline, laid out, with
  well-formed tokens.
- **The other threads' steps a run takes** (`IEnvSteps`): for each of
  their events, some step of theirs to its view and bytes; none for an
  observation of the call's operations alone (`IEnvSteps.own`).
- **Lifted runs** (`ILiftTrace`): for each operation, a run of the
  call's own steps alone, no other threads' step among them, to its
  lifted next state; for each other threads' event, a step of theirs to
  its view and bytes, so every other threads' step of a lifted run is
  one its observation names (none for an observation of the call's
  operations alone, `ILiftTrace.grun_own`). Under `ILifts`, from a
  state of the discipline at `Q`, laid out, with well-formed tokens,
  every lifted run ends at a state at the run's last call state where
  `Fin` holds (`ILifts.fin`); along the steps `IEnvSteps` names one
  exists (`ILifts.trace`, each operation lifted by `CallStep.liftOwnIn`);
  each is a run of own and other steps (`ILiftTrace.grun`; together
  `ILifts.run`).
  An other threads' step keeps the call's tokens in the lists it found
  them in (`OtherStep.tok_mem`).
- **The sequential case** (`LegalRun.iLifts_entry`): a legal run, with
  no other thread's event, meets `ILifts` from the entry's conditions
  (`LiftEntry`), as `LegalRun.liftOwn_entry` lifts it.
- **The generic lift** (`IRun.iLifts`): a run among other threads'
  changes meets `ILifts`, from a state of the discipline, laid out,
  with well-formed tokens, at its first state, and, when the run has an
  operation of the call's, the call's marking idle and its raw blocks
  packable; the lift's conditions there when it starts with an
  operation (`LiftAt`, trusted, `LiftEntry`'s at any state at the
  call's); and what `IRestarts` (trusted) asks after each other
  threads' change (`LiftAt` where an operation follows) and at the
  end: along the call's operations the conditions carried as in the
  sequential case, each operation's domain derived from them
  (`LiftStepOK.of_entry`); after an other threads' change restarted at
  the state their step leaves, its own anchor with no skip
  (`RunState.At.eq_liftIn`), its global invariant from the discipline,
  the layout and the tokens (`CallGlobal.of_at`), its ledger premise
  from the discipline there (`Discipline.callReads_of_at`, under the
  interim premises of `Discipline.callReads_at`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## Other threads' steps keep the call's tokens -/

/-- An other threads' step keeps the global token lists, or is an
allocator step. -/
theorem EnvStep.lists {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') :
    (s'.raw = s.raw ∧ s'.resv = s.resv) ∨ AllocStep A c p s s' := by
  cases h with
  | prim h => exact .inl h.store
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
    rcases hc.kinds with hp | ⟨-, hr, hv⟩ | ⟨-, e⟩
    · exact .inl hp.store
    · exact .inl ⟨hr, hv⟩
    · exact .inl ⟨by rw [e], by rw [e]⟩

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
global list it was in** (`OtherStep.tokens`: its count kept). -/
theorem OtherStep.tok_mem {Q : Nat → Prop} {hf c p : Nat → Nat} {σ σ' : RunState}
    (h : OtherStep A Ψ Q hf c p σ σ') {b : Nat × Nat} (hb : σ.mineTok b) :
    (b ∈ σ.g.raw → b ∈ σ'.g.raw) ∧ (b ∈ σ.g.resv → b ∈ σ'.g.resv) := by
  rcases h.step.lists with ⟨hr, hv⟩ | ha
  · rw [hr, hv]; exact ⟨id, id⟩
  · exact ha.tok_mem (h.tokens b (.inl hb)).1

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
    rfl rfl rfl rfl (fun q => by rw [h.mine]) h.mineTok rfl).symm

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
  releasing a reference it does not hold) asks nothing.
Each rest is asked only of a state of the discipline at `Q`, laid out,
with well-formed tokens, which every lifted run to it keeps (`ILifts.fin`).
An event of the other threads' changes the call's references and
tokens by none (`OtherStep.mine_eq`, `OtherStep.tokens`), as `IRun`'s
event keeps them. -/
def ILifts (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop
  | σ, s, [] => Fin σ s
  | σ, s, .own t :: evs => σ.g.CallIdle ∧ LiftStepOK Q₀ hf G σ s t ∧
      ∀ K₂, CallStepSkips s t K₂ →
        Discipline Q hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
        ILifts A Ψ Q₀ Q hf G Fin
          (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∀ c p σ', OtherStep A Ψ Q hf c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      Discipline Q hf σ' → σ'.Laid A hf → σ'.g.TokensOK →
        ILifts A Ψ Q₀ Q hf G Fin σ' (s.withView V rd) evs

/-- **The other threads' steps an observed run takes**, from the run
state `σ` the call state `s` lifts to, through the events `evs`, as
`ILifts` recurses: an operation's, after each record of skips it may
leave; for each other threads' event, a step of theirs (`OtherStep`, at
`Q`) from `σ` to a state at its view and bytes, the rest from there;
each rest asked only of a state of the discipline at `Q`, laid out, with
well-formed tokens, as `ILifts`'s.
Not what the code's contract asks: the premise under which
`ILifts.trace` builds a lifted run, met by an observation with no other
threads' event (`IEnvSteps.own`). Its operation case asks every record
of skips, so an actual interleaving, which takes one, need not give it;
an interleaved application reads the lifted run it took directly
(`ILifts.fin`). -/
def IEnvSteps (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) :
    RunState → CallState → List CallEvent → Prop
  | _, _, [] => True
  | σ, s, .own t :: evs => ∀ K₂, CallStepSkips s t K₂ →
      Discipline Q hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
      IEnvSteps A Ψ Q hf
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∃ c p σ', OtherStep A Ψ Q hf c p σ σ' ∧ σ'.g.V = V ∧ σ'.g.rd = rd ∧
      (Discipline Q hf σ' → σ'.Laid A hf → σ'.g.TokensOK → IEnvSteps A Ψ Q hf σ' (s.withView V rd) evs)

/-- An observation of the call's operations alone takes no other
threads' step. -/
theorem IEnvSteps.own {Q : Nat → Prop} {hf : Nat → Nat} :
    ∀ (tr : List CallState) (σ : RunState) (s : CallState), IEnvSteps A Ψ Q hf σ s (tr.map .own)
  | [], _, _ => trivial
  | _ :: tr, _, _ => fun _ _ _ _ _ => IEnvSteps.own tr _ _

/-- **A lifted run of an observation**, from the run state `σ` the call
state `s` lifts to, through the events `evs`, to `τ`: for each of the
call's operations, a run of its own steps alone, no other threads' step
among them, to the lift of `σ` to its
next state (`RunState.liftIn`, `σ`'s ledger followed by a record of
skips `K₂` the operation may leave, the global token lists as it leaves
them, `tokNext`); for each other threads' event, a step of theirs
(`OtherStep`, at `Q`) to a state at its view and bytes. So every other
threads' step of a lifted run is one the observation names: an
operation's run admits none (`GRun` with no environment step), which
`CallStep.liftOwnIn` gives for any environment. The trace of an
interleaved execution as the model runs it: `ILifts` gives `Fin` at
the end of every one (`ILifts.fin`), and `IEnvSteps` that one exists
(`ILifts.trace`). -/
inductive ILiftTrace (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) :
    RunState → CallState → List CallEvent → RunState → Prop
  | nil (σ : RunState) (s : CallState) : ILiftTrace A Ψ Q₀ Q hf σ s [] σ
  | own {σ τ : RunState} {s t : CallState} {evs : List CallEvent} {K₂ : List InFlight}
      {c p : Nat → Nat} :
      CallStepSkips s t K₂ →
      GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      ILiftTrace A Ψ Q₀ Q hf
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs τ →
      ILiftTrace A Ψ Q₀ Q hf σ s (.own t :: evs) τ
  | env {σ σ' τ : RunState} {s : CallState} {V : AllocView} {rd : ByteReader}
      {evs : List CallEvent} {c p : Nat → Nat} :
      OtherStep A Ψ Q hf c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      ILiftTrace A Ψ Q₀ Q hf σ' (s.withView V rd) evs τ →
      ILiftTrace A Ψ Q₀ Q hf σ s (.env V rd :: evs) τ

/-- A lifted run is a run of the call's own steps and the other
threads'. -/
theorem ILiftTrace.grun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState} {s : CallState}
    {evs : List CallEvent} (h : ILiftTrace A Ψ Q₀ Q hf σ s evs τ) :
    ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ τ := by
  induction h with
  | nil σ _ => exact ⟨_, _, .done σ⟩
  | own _ hr _ ih =>
    obtain ⟨c, p, hr'⟩ := ih
    exact ⟨_, _, (hr.mono (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim).append hr'⟩
  | env hO _ _ _ ih => obtain ⟨c, p, hr'⟩ := ih; exact ⟨_, _, .env hO hr'⟩

/-- **A lifted run of an observation of the call's operations alone
takes no other threads' step**: each operation's run admits none
(`ILiftTrace.own`), and there is no other threads' event. -/
theorem ILiftTrace.grun_own {Q₀ Q : Nat → Prop} {hf : Nat → Nat} :
    ∀ {tr : List CallState} {σ τ : RunState} {s : CallState},
      ILiftTrace A Ψ Q₀ Q hf σ s (tr.map .own) τ →
      ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ τ
  | [], _, _, _, h => by cases h; exact ⟨_, _, .done _⟩
  | _ :: _, _, _, _, h => by
    cases h with
    | own _ hr htr =>
      obtain ⟨c, p, hr'⟩ := ILiftTrace.grun_own htr
      exact ⟨_, _, hr.append hr'⟩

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
(`RunState.At.liftIn_next`, `OtherStep.tok_mem`). -/
theorem ILifts.fin (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    ∀ {σ τ : RunState}, ILifts A Ψ Q₀ Q hf G Fin σ s evs → ILiftTrace A Ψ Q₀ Q hf σ s evs τ →
      σ.At s → Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → τ.At u ∧ Fin τ u := by
  induction h with
  | nil s => intro σ τ hI htr hA _ _ _; cases htr; exact ⟨hA, hI⟩
  | @own s t u evs hs _ ih =>
    intro σ τ hI htr hA hd hl ht
    obtain ⟨-, -, hk⟩ := hI
    cases htr with
    | own hS hr₀ htr =>
    have hr := hr₀.mono (env' := OtherStep A Ψ Q hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
    have hd₁ := (hr.callMut hd hQ₀ hM).1
    have hl₁ := hr.laidMut hd hQ₀ hM hl
    have ht₁ := hr.tokensMut hd hQ₀ hM hl ht
    exact ih (hk _ hS hd₁ hl₁ ht₁) htr (hA.liftIn_next hnd) hd₁ hl₁ ht₁
  | @env s u V rd evs _ ih =>
    intro σ τ hI htr hA hd hl ht
    cases htr with
    | @env _ σ' _ _ _ _ _ c p hO hV hrd htr =>
    have hd' := (hO.discipline hd).2.1
    have hl' := hO.laid hd hl
    have ht' := hO.1.tokens hl ht
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO.mine_eq]; exact hA.mine, by rw [hO.mineTok_eq]; exact hA.mineTok,
        fun b hb => (hO.tok_mem ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (hO.tok_mem ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    exact ih (hI c p σ' hO hV hrd hd' hl' ht') htr hA' hd' hl' ht'

/-- **Along the other threads' steps an observation takes, it has a
lifted run**: each operation lifted where it runs (`CallStep.liftOwnIn`,
from the state as its own lift, `RunState.At.eq_liftIn`), each other
threads' event the step `IEnvSteps` names. -/
theorem ILifts.trace (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    ∀ {σ : RunState}, ILifts A Ψ Q₀ Q hf G Fin σ s evs → IEnvSteps A Ψ Q hf σ s evs → σ.At s →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → ∃ τ, ILiftTrace A Ψ Q₀ Q hf σ s evs τ := by
  induction h with
  | nil s => exact fun _ _ _ _ _ _ => ⟨_, .nil _ _⟩
  | @own s t u evs hs _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨hidle, hdom, hk⟩ := hI
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
    obtain ⟨K₂, hS, c, p, hr⟩ := CallStep.liftOwnIn (Q := Q₀) (hf := hf) (κ := σ) (K := [])
      hidle hA.raw hA.resv hA.nodup hs (by rw [e]; exact hd.mono hQ₀) (by rw [e]; exact hl) ht₀
      (by rw [e]; exact hdom)
    have hr₀ := hr (Qm := Q) (env := fun _ _ _ _ => False)
    rw [e, List.nil_append] at hr₀
    have hr' := hr₀.mono (env' := OtherStep A Ψ Q hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
    have hd₁ := (hr'.callMut hd hQ₀ hM).1
    have hl₁ := hr'.laidMut hd hQ₀ hM hl
    have ht₁ := hr'.tokensMut hd hQ₀ hM hl ht
    obtain ⟨τ, htr⟩ := ih (hk K₂ hS hd₁ hl₁ ht₁) (hE K₂ hS hd₁ hl₁ ht₁) (hA.liftIn_next hnd) hd₁ hl₁ ht₁
    exact ⟨τ, .own hS hr₀ htr⟩
  | @env s u V rd evs _ ih =>
    intro σ hI hE hA hd hl ht
    obtain ⟨c, p, σ', hO, hV, hrd, hE'⟩ := hE
    have hd' := (hO.discipline hd).2.1
    have hl' := hO.laid hd hl
    have ht' := hO.1.tokens hl ht
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO.mine_eq]; exact hA.mine, by rw [hO.mineTok_eq]; exact hA.mineTok,
        fun b hb => (hO.tok_mem ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (hO.tok_mem ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    obtain ⟨τ, htr⟩ := ih (hI c p σ' hO hV hrd hd' hl' ht') (hE' hd' hl' ht') hA' hd' hl' ht'
    exact ⟨τ, .env hO hV hrd htr⟩

/-- **A call's run among other threads is a run of its own steps and
the other threads'**: along the other threads' steps the observation
takes (`IEnvSteps`), a lifted run exists (`ILifts.trace`), it is a run
of own and other steps (`ILiftTrace.grun`), and it ends at a state at
the run's last call state where `Fin` holds (`ILifts.fin`). -/
theorem ILifts.run (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u)
    {σ : RunState} (hI : ILifts A Ψ Q₀ Q hf G Fin σ s evs) (hE : IEnvSteps A Ψ Q hf σ s evs)
    (hA : σ.At s) (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK) :
    ∃ c p τ, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ τ ∧ τ.At u ∧ Fin τ u := by
  obtain ⟨τ, htr⟩ := ILifts.trace hQ₀ hM h hI hE hA hd hl ht
  obtain ⟨c, p, hr⟩ := htr.grun
  exact ⟨c, p, τ, hr, ILifts.fin hQ₀ hM h hI htr hA hd hl ht⟩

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
(`OtherStep.discipline`), under the same interim premises stated there. -/
theorem Discipline.callReads_of_at {σ : RunState} {s : CallState} (hd : Discipline Q hf σ)
    (ha : σ.At s)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, σ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D)
    (hneg : ∀ y o, σ.g.V.heap y = some o → (rcKind o.1.rc).logical.isSome →
      (s.Reads G y ∨ ∃ a n l, PendingOp.acquire a n l ∈ σ.g.pend ∧ s.Reads G a ∧
        (∃ oa, σ.g.V.heap a = some oa ∧ (rcKind oa.1.rc).logical.isSome) ∧ y ∈ l.nodes) →
      σ.g.L.count (.skippedInc y) = 0 ∧ resetDown σ.g.L y = 0)
    (hzero : ∀ c o, InFlight.reset c 0 ∈ σ.g.L → s.Reads G c → σ.g.V.heap c = some o →
      (rcKind o.1.rc).logical.isSome →
      Kept (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D σ.g.V.heap c)
    (hedge : ∀ r c o, InFlight.edgeInc r c ∈ σ.g.L → s.Reads G c → σ.g.V.heap c = some o →
      (rcKind o.1.rc).logical.isSome →
      Kept (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D σ.g.V.heap c) :
    CallReads G (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D s :=
  hd.callReads_at (K := []) (List.append_nil _).symm ha.view.symm ha.mine.symm hroots hneg hzero hedge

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
the call's, the lift's conditions there (`LiftAt`, at `Q₀`; not after
the last event or before another other threads' one, where `ILifts`
asks no operation's domain); `Fin` at the end. Each asked only of a state of the discipline at
`Q`, laid out, with well-formed tokens, and after an other threads'
step, at the call's state (`RunState.At`, which the step keeps). The operations' domains are not
asked: `IRun.iLifts` derives them from these. -/
def IRestarts (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop
  | σ, s, [] => Fin σ s
  | σ, s, .own t :: evs => ∀ K₂, CallStepSkips s t K₂ →
      Discipline Q hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
      IRestarts A Ψ Q₀ Q hf G Fin
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∀ c p σ', OtherStep A Ψ Q hf c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      Discipline Q hf σ' → σ'.Laid A hf → σ'.g.TokensOK → σ'.At (s.withView V rd) →
        (∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ' (s.withView V rd)) ∧
          IRestarts A Ψ Q₀ Q hf G Fin σ' (s.withView V rd) evs

/-- **The call's global invariant at a run state at its state**, no
skip recorded yet: the discipline's global invariant, the call's
tokens' blocks pending, apart and free (`RunState.Laid`,
`GState.TokensOK`), the counts in range. -/
theorem CallGlobal.of_at {σ : RunState} {s : CallState} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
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

/-- What the call reads at a run state at its state is laid out, from
the lift's conditions there (`LiftAt`), its raw blocks packable. -/
theorem LiftAt.readsLaid {σ : RunState} {s : CallState} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ha : σ.At s) (h : LiftAt Q₀ hf G σ s) (hpk : ∀ b ∈ s.raw, Packable b.1) :
    s.ReadsLaid A G [] := by
  refine ⟨⟨fun a => a ∈ σ.g.D ∨ ¬ Visible hf σ a, by rw [← ha.view, ← ha.bytes]; exact hl,
    fun c o hc _ hx => ?_⟩, h.storage, hpk, fun _ h => by cases h⟩
  obtain ⟨hca, hcD⟩ := CallState.Reads.callAccessible_of_discipline hd (by rw [ha.view])
    (fun q hq => hq.elim (fun h => .inl (by rw [← ha.mine] at h; omega))
      fun h' => (h.roots q h').imp (fun h => by omega) fun h => by rw [ha.view]; exact h) hc
  exact hx.elim hcD fun hv => hv hca.visible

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
      ((∃ t, CallEvent.own t ∈ evs) → κ.g.CallIdle) →
      (κ.liftIn K s R Rv).At s → Discipline Q hf (κ.liftIn K s R Rv) →
      (κ.liftIn K s R Rv).g.TokensOK → ((∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1) →
      (∀ t evs', evs = .own t :: evs' →
        CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K ∧
        CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s ∧ s.ReadsLaid A G [] ∧
        (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) ∧
        (∀ c, s.Reads G c → Q₀ c → ∀ o, s.view.heap c = some o → o.1.rc = 0)) →
      IRestarts A Ψ Q₀ Q hf G Fin (κ.liftIn K s R Rv) s evs →
      ILifts A Ψ Q₀ Q hf G Fin (κ.liftIn K s R Rv) s evs := by
  induction h with
  | nil s => intro κ K R Rv _ _ _ _ _ _ hI; exact hI
  | @own s t u evs hs _ ih =>
    intro κ K R Rv hidle hA hd ht _ hB hI
    obtain ⟨hC, hR, hW, hroots, hP⟩ := hB t evs rfl
    have hidle := hidle ⟨t, List.mem_cons_self⟩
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
      (StepLedgerOK.of_entry hd₀ hC hR hroots) hC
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
        fun x hx hq o' ho' => by
          rcases hb.1 x hx with hx' | hn
          · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd₀.present x hq)
            obtain ⟨o'', ho'', h0⟩ := hkeep ho (hP x hx' hq o ho)
            rw [ho'] at ho''; cases ho''; exact h0
          · have := hd₀.present x hq
            simp only [RunState.liftIn] at this; rw [hn] at this; cases this⟩) hI₁
  | @env s u V rd evs _ ih =>
    intro κ K R Rv hidle hA hd ht hpk _ hI c p σ' hO hV hrd hd' hl' ht'
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO.mine_eq]; exact hA.mine, by rw [hO.mineTok_eq]; exact hA.mineTok,
        fun b hb => (hO.tok_mem ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (hO.tok_mem ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    obtain ⟨hLA, hI'⟩ := hI c p σ' hO hV hrd hd' hl' ht' hA'
    have hidle' : (∃ t, CallEvent.own t ∈ evs) → σ'.g.CallIdle := fun ⟨t, ht⟩ =>
      GState.callIdle_of_filter (by
        rw [hO.callMarks]
        exact List.filter_eq_nil_iff.mpr fun r hr => by
          simp [hidle ⟨t, List.mem_cons_of_mem _ ht⟩ r hr])
    have hpk' : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ (s.withView V rd).raw, Packable b.1 :=
      fun ⟨t, ht⟩ => hpk ⟨t, List.mem_cons_of_mem _ ht⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := σ') (K := []) (R := σ'.g.raw) (Rv := σ'.g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t evs' he =>
        have hL := hLA t evs' he
        have hpk := hpk' ⟨t, by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_at hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaid hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this

/-- **A run among other threads' changes meets what the lift asks**,
for `Q₀ ⊆ Q` (what the call's own steps protect, the other threads'
steps protect too), from a run state `σ` at its first state
(`RunState.At`), of the discipline, laid out, with well-formed tokens,
and, when the run has an operation of the call's, the call's own
marking idle and its raw blocks packable, under the lift's conditions
there (`LiftAt`, at `Q₀`, asked when the run starts with an operation)
and
what `IRestarts` asks after each other threads' change and at the end:
`IRun.iLifts_in` from `σ`, its own anchor. These are what the lift
asks (`ILifts`), conditional on each event's other threads' steps; a
lifted run exists along the steps `IEnvSteps` names, from the caller's
frame holding the rest of `Q` (`ILifts.run`'s premises): an observed
other threads' event no step of theirs takes meets `ILifts` vacuously
and lifts to nothing. -/
theorem IRun.iLifts (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) {σ : RunState} (ha : σ.At s) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : (∃ t, CallEvent.own t ∈ evs) → σ.g.CallIdle)
    (hL : ∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ s)
    (hpk : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1)
    (hI : IRestarts A Ψ Q₀ Q hf G Fin σ s evs) :
    ILifts A Ψ Q₀ Q hf G Fin σ s evs := by
  have e := ha.eq_liftIn fun q => by have := hd.held_ge q; omega
  have := h.iLifts_in (Ψ := Ψ) (Fin := Fin) hQ₀ (κ := σ) (K := []) (R := σ.g.raw) (Rv := σ.g.resv) hidle
    (by rw [e]; exact ha) (by rw [e]; exact hd) (by rw [e]; exact ht) hpk (fun t evs' he =>
      have hL := hL t evs' he
      have hpk := hpk ⟨t, by rw [he]; exact List.mem_cons_self⟩
      ⟨CallGlobal.of_at hd hl ht ha hL.ranges, hL.reads, hL.readsLaid hd hl ha hpk, hL.roots, hL.protect⟩)
    (by rw [e]; exact hI)
  rwa [e] at this

end Restart

end LeanObjectModel
