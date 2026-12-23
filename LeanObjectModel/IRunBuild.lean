/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkSegFrame
public import LeanObjectModel.CallStableKeep
public import LeanObjectModel.CallLiftLe
public import LeanObjectModel.RangeKeep

/-!
# The restarts of a run among other threads, built (IRUN-BUILD)

`IRun.iLiftsLe` asks what `IRestartsPLe` asks after each other threads'
change, each mark and each ref exchange (`LiftAtLe` where an operation
of the call's follows). This file derives those conditions, for a run of
the call's operations and the other threads' changes (IRUN-BUILD-1),
from the run itself and an invariant carried along it (`RestartOK`):
what the call reads of `Q₀` at most at count 0. A shared object of `Q₀`
another thread reaches is admitted, read by the call after a window's
saved word is put back or another thread stores a reference to it; the
other threads' steps keep a count at most 0 so (`OtherStepP.nonpos`), as
do the call's (`CallStep.keep_nonpos`), and what the call reads after
another thread's step it read before, or the threads reached, where an
object of `Q` at a positive count is not (`DisciplineP.owned`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **What a restart of the call's run carries** at the run state `σ`
and the call state `s`: the globals rooted, what the call reads of `Q₀`
at most at count 0 (persistent or multi-threaded), and every count in
range (`LiftAtLe`'s `roots`, `protect`, `ranges`). -/
structure RestartOK (Q₀ : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop) (σ : RunState)
    (s : CallState) : Prop where
  roots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D
  protect : ∀ c, s.Reads G c → Q₀ c → ∀ o, s.view.heap c = some o → o.1.rc ≤ 0
  ranges : ∀ c o, s.view.heap c = some o → RcRange o.1.rc

section Restart

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop}

/-- **What the call reads it reaches by owning edges from its own
references and its globals**, under the discipline, for a call state
over the run state's heap holding the run state's `mine`, its globals
rooted: as `CallState.Reads.callAccessible_of_disciplineP`, but rooted
at the call's references and its globals alone, not its caller's. -/
theorem CallState.Reads.ownedReach {Pw : Nat → Prop} {cs : CallState} {s : RunState}
    (hd : DisciplineP Q Pw hf s) (hH : cs.view.heap = s.g.V.heap) (hm : cs.held = s.mine)
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ s.g.D)
    {x : Nat} (h : cs.Reads G x) :
    OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun r => 0 < s.mine r ∨ G r) x ∧
      CallAccessible hf s x := by
  unfold CallState.Reads at h
  rw [hH, hm] at h
  induction h with
  | root hr =>
    refine ⟨.root hr, .root ?_⟩
    rcases hr with hr | hg
    · exact .inl (by omega)
    · exact (hroots _ hg).imp (fun h => by omega) id
  | @edge y z o _ hy hmem ih =>
    have hpos := List.count_pos_iff.mpr hmem
    have hst := hd.noStale ih.2.visible z
    exact ⟨.edge ih.1 hy (by rw [hst]; exact hpos) trivial, .edge ih.2 hy (by rw [hst]; exact hpos) trivial⟩

/-- Conversely, what the call reaches by owning edges from its own
references and its globals it reads. -/
theorem OwnedReach.reads {cs : CallState} {s : RunState} (hH : cs.view.heap = s.g.V.heap)
    (hm : cs.held = s.mine) {x : Nat}
    (h : OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun r => 0 < s.mine r ∨ G r) x) :
    cs.Reads G x := by
  unfold CallState.Reads
  rw [hH, hm]
  induction h with
  | root hr => exact .root hr
  | @edge y z o _ hy hlt _ ih => exact .edge ih hy (List.count_pos_iff.mp (by omega))


/-- **Another thread's step keeps a protected count at most 0 so**: an
object of `Q` at count 0 is unchanged, or written with its header kept
(`SharedWrite`); a negative one takes a `CountMove`, which keeps it
negative (`CountMove.neg`), or a `SharedWrite` (`OtherStepP.frame`). -/
theorem OtherStepP.nonpos {Pw : Nat → Prop} {c p : Nat → Nat} {σ σ' : RunState}
    (h : OtherStepP A Ψ Q Pw hf c p σ σ') (hd : DisciplineP Q Pw hf σ) {a : Nat} {o o' : Obj}
    (hq : Q a) (ho : σ.g.V.heap a = some o) (h0 : o.1.rc ≤ 0) (ho' : σ'.g.V.heap a = some o') :
    o'.1.rc ≤ 0 := by
  have hfr := h.frame hd
  rcases hfr.1 a o o' hq ho ho' with ⟨-, hm⟩ | ⟨-, hw⟩
  · by_cases hz : o.1.rc = 0
    · rcases hfr.2.1 a o hq ho (by omega) with e | ⟨-, o'', ho'', hw⟩
      · rw [e, ho] at ho'; cases ho'; exact h0
      · rw [ho''] at ho'; cases ho'
        have e := congrArg Prod.fst hw.1
        rw [e]; exact h0
    · exact Int.le_of_lt (CountMove.neg hm (by omega)).1
  · have e := congrArg Prod.fst hw.1
    rw [e]; exact h0

/-- **An object of `Q` the threads reach is at most at count 0**: one at
an unshared count, positive or stuck single-threaded, no thread reaches
(`DisciplineP.owned`). -/
theorem DisciplineP.nonpos_of_accessible {Pw : Nat → Prop} {σ : RunState} (hd : DisciplineP Q Pw hf σ)
    {a : Nat} {o : Obj} (hq : Q a) (ho : σ.g.V.heap a = some o) (hacc : Accessible hf σ a) :
    o.1.rc ≤ 0 := by
  cases hu : isUnshared o.1.rc
  · simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
    omega
  · exact absurd hacc (hd.owned a o hq ho hu).1

/-- **What the call reads of `Q₀` after another thread's step stays at
most at count 0**: an object the call reads after the step it read
before, or the other threads reached, or an operation in flight exposed
(`OtherStepP.reach_back_gen`, rooted at the call's references and its
globals; an operation in flight's reach the threads reach,
`GState.PendReach.accessible`); one of `Q₀` read before is at most at
count 0 (`RestartOK.protect`), one the threads reach too
(`DisciplineP.nonpos_of_accessible`), and the step keeps it so
(`OtherStepP.nonpos`). A window's saved word on a ref the call reads, put
back by its `getClose`, is one an operation in flight exposed; another
thread's store of a reference it holds, one the threads reached. A
persistent object off the deletion list stays so
(`EnvStepP.persistent_fwd`), so the globals stay rooted; every count
stays in range (`OtherStepP.ranges`). -/
theorem RestartOK.other {Pw : Nat → Prop} {c p : Nat → Nat} {σ σ' : RunState} {s : CallState}
    {V : AllocView} {rd : ByteReader} (hJ : RestartOK Q₀ hf G σ s) (hA : σ.At s)
    (h : OtherStepP A Ψ Q Pw hf c p σ σ') (hd : DisciplineP Q Pw hf σ) (hd' : DisciplineP Q Pw hf σ')
    (hQ₀ : ∀ a, Q₀ a → Q a) (hA' : σ'.At (s.withView V rd)) :
    RestartOK Q₀ hf G σ' (s.withView V rd) := by
  have hV : σ'.g.V = V := hA'.view
  have hr : ∀ c o, V.heap c = some o → RcRange o.1.rc := by
    rw [← hV]; exact h.ranges fun c o hc => hJ.ranges c o (by rw [← hA.view]; exact hc)
  have hsh := hd.deletions
  have hkeep : ∀ {a : Nat} {o : Obj}, σ.g.V.heap a = some o → o.1.rc = 0 → a ∉ σ.g.D →
      (∃ o', σ'.g.V.heap a = some o' ∧ o'.1.rc = 0) ∧ a ∉ σ'.g.D :=
    fun ho h0 hD => EnvStepP.persistent_fwd h.step hsh ho h0 hD
  have hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, (s.withView V rd).view.heap g = some o ∧ o.1.rc = 0) ∧
      g ∉ σ'.g.D := fun g hg => (hJ.roots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ => by
    obtain ⟨⟨o', ho', h0'⟩, hD'⟩ := hkeep (by rw [hA.view]; exact ho) h0 hD
    exact ⟨⟨o', by rw [← hV]; exact ho', h0'⟩, hD'⟩
  refine ⟨hroots, fun x hx hq o' ho' => ?_, hr⟩
  obtain ⟨hreach, -⟩ := CallState.Reads.ownedReach hd' (cs := s.withView V rd)
    (by rw [hV]; rfl) (by rw [hA'.mine])
    (fun g hg => (hroots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ => ⟨⟨o, by rw [hV]; exact ho, h0⟩, hD⟩) hx
  have hRd : ∀ {y z : Nat} {o : Obj}, s.Reads G y → σ.g.V.heap y = some o →
      σ.g.L.count (.stale y z) < o.2.refs.count z → s.Reads G z := fun hy ho hlt => by
    unfold CallState.Reads at hy ⊢
    exact .edge hy (by rw [← hA.view]; exact ho) (List.count_pos_iff.mp (by omega))
  have hrt : ∀ r, (0 < σ'.mine r ∨ G r) → σ.g.V.heap r = none ∨ OtherAccessible hf σ r ∨
      s.Reads G r ∨ (PendStep A c p σ.g σ'.g ∧ σ.g.PendReach r) := fun r hr' => by
    refine .inr (.inr (.inl (.root ?_)))
    rcases hr' with hr' | hg
    · rw [h.mine_eq, hA.mine] at hr'; exact .inl hr'
    · exact .inr hg
  have hback : σ.g.V.heap x = none ∨ OtherAccessible hf σ x ∨ s.Reads G x ∨
      (PendStep A c p σ.g σ'.g ∧ σ.g.PendReach x) := by
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨-, hc0⟩ | hc
    · exact h.reach_back_gen hsh (h.unparked_of_unmark hmk) hRd hrt hreach
    · exact h.reach_back_gen hsh (fun q hq => by subst hc0; exact absurd hq (Nat.lt_irrefl 0)) hRd
        hrt hreach
    · refine .inr (.inr (.inl (OwnedReach.reads (cs := s) (by rw [hA.view]) (by rw [hA.mine])
        ((hc.reach_back hreach).trans_roots fun r hr' => .root ?_))))
      rcases hr' with hr' | hg
      · rw [h.mine_eq] at hr'; exact .inl hr'
      · exact .inr hg
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present x (hQ₀ x hq))
  have h0 : o.1.rc ≤ 0 := by
    rcases hback with hn | hoa | hrd | ⟨-, hpr⟩
    · rw [ho] at hn; cases hn
    · exact hd.nonpos_of_accessible (hQ₀ x hq) ho hoa.accessible
    · exact hJ.protect x hrd hq o (by rw [← hA.view]; exact ho)
    · exact hd.nonpos_of_accessible (hQ₀ x hq) ho (GState.PendReach.accessible hd.pendWF hd.committed hpr)
  exact h.nonpos hd (hQ₀ x hq) ho h0 (by rw [hV]; exact ho')

/-- **What the call reads at a tracked count is allocator-backed**, at a
call state: `DropStorage`'s backing clause over what it reads. Not
derived at a restart: the other threads' in-place rewrite
(`EnvStepP.assumed`) admits a sized object's extent shrinking in its
block, which no runtime path does (`STATUS.md`, ASSUMED-BACKING). -/
def CallState.ReadsBacked (G : Nat → Prop) (s : CallState) : Prop :=
  ∀ c, s.Reads G c → ∀ o, s.view.heap c = some o → (rcKind o.1.rc).logical.isSome →
    AllocBacked s.view c o

/-- **What a run's restarts ask of its observed views** (IRUN-BUILD-1),
along the events from the call state `s`: at each other threads'
change, when an operation of the call's follows, what the call reads
there at a tracked count allocator-backed (`CallState.ReadsBacked`). -/
def CallEvent.EnvRestarts (G : Nat → Prop) : CallState → List CallEvent → Prop
  | _, [] => True
  | _, .own t :: evs => CallEvent.EnvRestarts G t evs
  | s, .env V rd :: evs =>
      (∀ t evs', evs = .own t :: evs' → (s.withView V rd).ReadsBacked G) ∧
      CallEvent.EnvRestarts G (s.withView V rd) evs
  | s, .mark _ _ V rd :: evs => CallEvent.EnvRestarts G (s.withView V rd) evs
  | _, .refSwap _ _ t :: evs => CallEvent.EnvRestarts G t evs

/-- **The lift's conditions at a restart** (`LiftAtLe`), from what a
restart carries (`RestartOK`), the discipline and the layout, in a
profile no wider than `2 ^ 48` (so every object packable,
`AddrProfile.packable_of_le`), what the call reads at a tracked count
allocator-backed. -/
theorem RestartOK.liftAtLe {Pw : Nat → Prop} {σ : RunState} {s : CallState}
    (hJ : RestartOK Q₀ hf G σ s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (hA : σ.At s)
    (htop : A.top ≤ 2 ^ 48) (hB : s.ReadsBacked G) : LiftAtLe Q₀ hf G σ s := by
  refine ⟨hd.callReads_of_at hA fun g hg => (hJ.roots g hg).imp (fun h => by omega)
      fun ⟨⟨o, ho, h0⟩, hD⟩ => ⟨⟨o, by rw [hA.view]; exact ho, h0⟩, hD⟩,
    fun c hc o ho ht => ⟨hB c hc o ho ht, ?_⟩, hJ.roots, hJ.protect, hJ.ranges⟩
  have hok := hl.1.ok (show σ.g.V.heap c = some o by rw [hA.view]; exact ho)
  exact AddrProfile.packable_of_le htop (by omega) hok.1.rangeOK

/-- **What a restart carries, after an operation of the call's**, at
its lifted next state: the globals rooted (`CallStep.keep_persistent`),
what the call reads of `Q₀` at most at count 0 (`StepBack`: read before
it, or new and so not of `Q₀`; `CallStep.keep_nonpos`), every count in
range (`CallGlobal`'s `objs`). -/
theorem RestartOK.callStep {Pw : Nat → Prop} {E : RuntimeEnv A} {σ : RunState} {s t : CallState}
    {K₂ : List InFlight} {R' Rv' : List (Nat × Nat)} (hJ : RestartOK Q₀ hf G σ s)
    (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK) (hA : σ.At s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (h : CallStep E G s t) :
    RestartOK Q₀ hf G (σ.liftIn K₂ t R' Rv') t := by
  have hC := CallGlobal.of_atP hd hl ht hA hJ.ranges
  have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
  have hR := hd.callReads_of_at hA fun g hg => (hJ.roots g hg).imp (fun h => by omega)
    fun ⟨⟨o, ho, h0⟩, hD⟩ => ⟨⟨o, by rw [hA.view]; exact ho, h0⟩, hD⟩
  have hd₀ : DisciplineP Q₀ Pw hf (σ.liftIn [] s σ.g.raw σ.g.resv) := by rw [e]; exact hd.mono hQ₀
  obtain ⟨Kc, -, hC', hb⟩ := h.callGlobal (G := G) (fun _ h => h)
    (StepLedgerOK.of_entryP hd₀ hC hR hJ.roots) hC
  refine ⟨fun g hg => (hJ.roots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ =>
      ⟨h.keep_persistent hC ho h0, hD⟩,
    fun x hx hq o' ho' => ?_, fun c o hc => (hC'.objs c o hc).1⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present x (hQ₀ x hq))
  rw [hA.view] at ho
  rcases hb.1 x hx with hx' | hn
  · exact h.keep_nonpos hC ho (hJ.protect x hx' hq o ho) ho'
  · rw [hn] at ho; cases ho

variable {E : RuntimeEnv A} {Fin : RunState → CallState → Prop}

/-- **The restarts of a run of the call's operations and the other
threads' changes, built** (IRUN-BUILD-1): what `IRestartsPLe` asks, from
a run state at its first state of the discipline, laid out, with
well-formed tokens, carrying what a restart carries (`RestartOK`), for
a run whose events are the call's operations and the other threads'
changes alone (no mark, no ref exchange), in a profile no wider than
`2 ^ 48`, its observed views as `CallEvent.EnvRestarts` asks, and `Fin`
at every state of the discipline at its last call state. Each other
threads' change carries `RestartOK` (`RestartOK.other`: a shared object
of `Q₀` another thread reaches, read after a window's saved word is put
back or after another thread's store, included), each operation
(`RestartOK.callStep`), and `LiftAtLe` is its consequence there
(`RestartOK.liftAtLe`). -/
theorem IRun.iRestartsPLe_ownEnv {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u) :
    (∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u → Fin τ u) →
    (∀ e ∈ evs, (∃ t, e = .own t) ∨ ∃ V rd, e = .env V rd) → CallEvent.EnvRestarts G s evs →
    ∀ {σ : RunState}, σ.At s → DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK →
      RestartOK Q₀ hf G σ s → IRestartsPLe A Ψ Q₀ Q Pw hf G Fin σ s evs := by
  induction h with
  | nil s => intro hFin _ _ σ hA hd hl ht _; exact hFin σ hd hl ht hA
  | @own s t u evs hs _ ih =>
    intro hFin hev hres σ hA hd hl ht hJ K₂ _ hd₂ hl₂ ht₂
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have hnd := hs.nodup_next (κ := σ) (K := []) hA.raw hA.resv hA.nodup (by rw [e]; exact ht)
    exact ih hFin (fun e he => hev e (List.mem_cons_of_mem _ he)) hres (hA.liftIn_next hnd) hd₂ hl₂ ht₂
      (hJ.callStep hd hl ht hA hQ₀ hs)
  | @env s u V rd evs _ ih =>
    intro hFin hev hres σ hA hd _ _ hJ c p σ' hO _ _ hd' hl' ht' hA'
    obtain ⟨hB, hres'⟩ := hres
    have hJ' := hJ.other hA hO hd hd' hQ₀ hA'
    exact ⟨fun t evs' he => hJ'.liftAtLe hd' hl' hA' htop (hB t evs' he),
      ih hFin (fun e he => hev e (List.mem_cons_of_mem _ he)) hres' hA' hd' hl' ht' hJ'⟩
  | mark =>
    intro _ hev
    rcases hev _ List.mem_cons_self with ⟨_, he⟩ | ⟨_, _, he⟩ <;> cases he
  | refSwap =>
    intro _ hev
    rcases hev _ List.mem_cons_self with ⟨_, he⟩ | ⟨_, _, he⟩ <;> cases he

/-- **A run of the call's operations and the other threads' changes
lifts** (IRUN-BUILD-1): `IRun.iLiftsLe` with neither its `LiftAtLe`
premise nor its `IRestartsPLe` one, from what a restart carries at the
run's first state (`RestartOK`: what the call reads of `Q₀` at most at
count 0), what the call reads there at a tracked count allocator-backed
when an operation comes first, and `IRun.iRestartsPLe_ownEnv`'s
premises; its raw blocks packable in a profile no wider than `2 ^ 48`. -/
theorem IRun.iLiftsLe_ownEnv {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hev : ∀ e ∈ evs, (∃ t, e = .own t) ∨ ∃ V rd, e = .env V rd) (hres : CallEvent.EnvRestarts G s evs)
    (hFin : ∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u → Fin τ u)
    {σ : RunState} (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s) (hB : ∀ t evs', evs = .own t :: evs' → s.ReadsBacked G)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs := by
  have hC := CallGlobal.of_atP hd hl ht hA hJ.ranges
  refine IRun.iLiftsLe hQ₀ h hA hd hl ht hidle (fun t evs' he => hJ.liftAtLe hd hl hA htop (hB t evs' he))
    (fun _ b hb => ?_) (IRun.iRestartsPLe_ownEnv hQ₀ htop h hFin hev hres hA hd hl ht hJ)
  have hp : b ∈ σ.g.V.pending := by rw [hA.view]; exact hC.raw_pending b hb
  obtain ⟨hn, hok, -⟩ := hl.2.2.1 b hp
  exact AddrProfile.packable_of_le htop hn hok.rangeOK

/-- `IRun.iLiftsLe_ownEnv` at `P = ⊥` (`ILifts`). -/
theorem IRun.iLiftsLe_ownEnv₀ (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hev : ∀ e ∈ evs, (∃ t, e = .own t) ∨ ∃ V rd, e = .env V rd) (hres : CallEvent.EnvRestarts G s evs)
    (hFin : ∀ τ : RunState, Discipline Q hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u → Fin τ u)
    {σ : RunState} (hA : σ.At s) (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s) (hB : ∀ t evs', evs = .own t :: evs' → s.ReadsBacked G)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    ILifts A Ψ Q₀ Q hf G Fin σ s evs :=
  IRun.iLiftsLe_ownEnv hQ₀ htop h hev hres hFin hA hd hl ht hJ hB hidle

end Restart

end LeanObjectModel
