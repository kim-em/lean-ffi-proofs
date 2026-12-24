/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.IRunBuild
public import LeanObjectModel.CallSummary
public import LeanObjectModel.RefSwapDomDerive

/-!
# The restarts built for runs with ref exchanges and fast-path marks (IRUN-BUILD-2a)

IRUN-BUILD-1 (`IRunBuild.lean`) builds the restarts a lift asks
(`IRestartsRLe`) for runs of the call's operations and the other threads'
changes. This file adds the call's ref exchanges and its marks whose root
is a scalar or shared (`CallState.FastMark`), the class whose marks take
`lean_mark_mt`'s fast path: the walk's one iteration skips the root, so
the mark changes nothing, and no segment of the call's own walk exists
for it (`OwnStepM.start_unshared`: a walk starts only at an object at an
unshared count). A mark at an unshared root (the slow path, the call's
walk among other threads' steps) is IRUN-BUILD-2b's.

- At a ref exchange, what a restart carries (`RestartOK`) is kept at the
  lifted next state (`RestartOK.refSwap`): the exchange changes no count,
  the ref keeps its header and allocator block, and what the call reads
  after it read before (the old word through the ref's slot, the new one
  a reference it held).
- The exchange's domain is the call's obligation: its ref outside `Q₀`
  when at a nonpositive count (at a positive one, `RestartOK.protect`
  gives it), and `RefSwapDom` at every state there carrying what a
  restart carries, reached or not
  (`SwapReadyDom`, the subsidiary `…_ofDom` builders). The headline
  builders (`IRun.iRestartsRLe_fast`, `IRun.iLiftsRLe_fast`) ask instead
  what REFSWAPDOM-DERIVE's core (`RefSwapEffect.refSwapDom`) leaves of
  `RefSwapDom`, its four residuals (`RefSwapResid`, `SwapReady`).
- A fast-path mark leaves the restart where it is.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **A mark on `lean_mark_mt`'s fast path** from the call state `s`: its
root a tagged scalar, or an object at a count that is not `is_unshared`
(persistent or multi-threaded). `IRun.mark` then leaves the view and
bytes as they are. -/
def CallState.FastMark (s : CallState) (w : Nat) : Prop :=
  IsScalar w ∨ ∃ o, s.view.heap w = some o ∧ isUnshared o.1.rc = false

/-- **`P` at each mark of a run's events**, at the state before it and its
root. -/
def CallEvent.MarksAll (P : CallState → Nat → Prop) : CallState → List CallEvent → Prop
  | _, [] => True
  | s, .mark w _ V rd :: evs => P s w ∧ CallEvent.MarksAll P (s.withView V rd) evs
  | s, e :: evs => CallEvent.MarksAll P (e.next s) evs

/-- **A ref exchange's domain, the call's obligation** (`IRestartsRLe`'s
ref exchange clause, its domain part): the ref outside `Q₀` when at a
nonpositive count before the exchange, and `RefSwapDom` at every run
state at the call state before it of the discipline, laid out, with
well-formed tokens, carrying what a restart carries (`RestartOK`) and
idle. -/
def SwapReadyDom (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat)
    (G : Nat → Prop) (s : CallState) (k : RefOp) (x : Nat) (t : CallState) : Prop :=
  ((∃ o, s.view.heap x = some o ∧ o.1.rc ≤ 0) → ¬ Q₀ x) ∧
    ∀ σ : RunState, σ.At s → DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK →
      RestartOK Q₀ hf G σ s → σ.g.CallIdle → RefSwapDom Ψ Q hf s.held σ k x t

/-- **What a ref exchange leaves its call** (REFST's residuals, the
domain `RefSwapEffect.refSwapDom` keeps of `RefSwapDom`), for a run
state `σ`, call states `s` and `t`, an operation `k` and an address `x`.
The fields assume nothing of these but the lookups and guards they
state: `o` is what `σ`'s heap holds at `x` and `b` the body `t`'s heap
holds there under `o`'s header. That `σ` is at `s`, that `x` is a ref
and that `t` is the exchange's next state come from where the residuals
are asked (`SwapReady`, `RefSwapEffect`):
- `hself`: at a positive count, when the new body `b` holds a reference
  to the ref itself, the call's references to it are at most the new
  body's (`s.held x ≤ b.refs.count x`), and the frame has no authority
  over it (`hf x = 0`): some `z ≠ x` with `CallAccessible hf σ z` (reached
  by owning edges from what the call or its caller holds, or from a
  persistent object off the deletion list) has an owning
  edge to the ref (`σ.g.OwnsEdge z x`). When the call holds more
  references than the new body, nothing is asked;
- `hput`: for a put (`k = .put`) into a shared ref (`isUnshared` false)
  at a nonpositive count, unless the ref is in `Q` and outside `Pw` (the
  guard `Q x → Pw x`; that case the discipline covers): no ref-get window
  open on it (no operation in flight with a saved word at `x`,
  `getWord?`);
- `hkeep`: for an exchange that is not a put (`k ≠ .put`) and a ref at a
  nonpositive count (both): for each level `(P, R)` of `(Q, hf) :: Ψ` and
  each object `a` it protects (`P a`), allocated at a negative count and
  held by the level at no count (`R a = 0`), when `R` retains `a`
  (`StableReach R σ.g a`), `R` retains the ref (`StableReach R σ.g x`),
  `a` is not reached in the stable log heap before the exchange by an
  owning path avoiding the ref from an object `r ≠ x` the level holds
  (`1 ≤ R r`; that case the core discharges), `a` is not reached there
  by an owning path avoiding the ref from a target `y ≠ x` of the new body
  whose new slots exceed the ledger's stale entries from `x` to it
  (`σ.g.L.count (.stale x y) < b.refs.count y`; that case, a path
  re-entering through the ref's new slot, the core discharges too): `a`
  is not reached there by an owning path avoiding the ref from a target
  `z ≠ x` to which the exchange drops a slot. That is, no protected
  object sits in this configuration, in which `R` retains it after the
  exchange by no stable path (`RefSwapEffect.keep_guards_excl`; the
  equivalence with retention after setting just `x` to `(o.1, b)`,
  `RefSwapEffect.keep_resid_iff`). It does not ask that `a` reach the
  ref, or the ref `a`;
- `hupd`: for any exchange, a put included, into a ref at a positive
  count that is not exclusive (exclusive: `hf x = 0` and every stable slot
  to `x` accounted for by a stale entry of the ledger), at each level
  whose count of the ref is within the frame's authority (`R x ≤ hf x`,
  possibly `0`): no protected object in `hkeep`'s configuration, the
  store in place of the exchange (there `R` retains it after the lift,
  `σ.liftIn [] t σ.g.raw σ.g.resv`, by no stable path:
  `RefSwapEffect.upd_guards_excl`; the equivalence with that retention,
  `RefSwapEffect.upd_resid_iff`). -/
structure RefSwapResid (Ψ : RetPolicy) (Q Pw : Nat → Prop) (hf : Nat → Nat) (s : CallState)
    (σ : RunState) (k : RefOp) (x : Nat) (t : CallState) : Prop where
  hself : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) → 0 < o.1.rc →
    0 < b.refs.count x → s.held x ≤ b.refs.count x → hf x = 0 →
      ∃ z, z ≠ x ∧ CallAccessible hf σ z ∧ σ.g.OwnsEdge z x
  hput : ∀ o, σ.g.V.heap x = some o → o.1.rc ≤ 0 → isUnshared o.1.rc = false →
    (Q x → Pw x) → k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none
  hkeep : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
    o.1.rc ≤ 0 → k ≠ .put →
    ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → ∀ a oa,
      P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
      StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
      ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
      ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
      ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a
  hupd : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
    0 < o.1.rc →
    ¬ (hf x = 0 ∧ ∀ z oz, σ.g.V.heap z = some oz →
      oz.2.stable.refs.count x ≤ σ.g.L.count (.stale z x)) →
    ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → R x ≤ hf x → ∀ a oa,
      P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
      StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
      ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
      ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
      ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a

/-- **A ref exchange's domain, the call's obligation**: the ref outside
`Q₀` when at a nonpositive count before the exchange, and what the
exchange leaves the call (`RefSwapResid`) at every run state at the call
state before it of the discipline, laid out, with well-formed tokens,
carrying `RestartOK` and idle.

It is the headline builders' ref exchange condition, and supplies the
domain part of `IRestartsRLe`'s ref exchange clause: `SwapReady.dom`
gives `SwapReadyDom` from it and the exchange's effect, through
`RefSwapEffect.refSwapDom`; `SwapReady.of_dom` gives it back
(`RefSwapEffect.residuals_of_refSwapDom`), so it asks no more. The
builder supplies the rest of the clause: the rooted globals
(`RestartOK.roots`), `¬ Q₀ x` at a positive count (`RestartOK.protect`),
and the restart at the lifted next state. -/
def SwapReady (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat)
    (G : Nat → Prop) (s : CallState) (k : RefOp) (x : Nat) (t : CallState) : Prop :=
  ((∃ o, s.view.heap x = some o ∧ o.1.rc ≤ 0) → ¬ Q₀ x) ∧
    ∀ σ : RunState, σ.At s → DisciplineP Q Pw hf σ → σ.Laid A hf → σ.g.TokensOK →
      RestartOK Q₀ hf G σ s → σ.g.CallIdle → RefSwapResid Ψ Q Pw hf s σ k x t

section Fast

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop}

/-- **The call's own start of a walk is at an object at an unshared
count**: for a state `s` with the global invariant (`s.g.Inv`), idle,
an own step to a state `s'` that is not idle is `MarkSplit.start`
(`OwnStepM.walk`); a root `w` of a marking record of the call's in `s'`
(`r.byCall`, `r.root = w`) is then an object of `s`'s heap whose count
is `is_unshared`. -/
theorem OwnStepM.start_unshared {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) (hidle : s.g.CallIdle)
    (hb : ¬ s'.g.CallIdle) {w : Nat} (hw : ∃ r ∈ s'.g.marks, r.byCall = true ∧ r.root = w) :
    ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = true := by
  rcases h.facts_or hinv with hF | hwk
  · exact absurd (by intro r hr; rw [hF.marks] at hr; exact hidle r hr) hb
  have hnil := GState.callIdle_iff.mp hidle
  obtain ⟨r, hr, hbc, hrw⟩ := hw
  have hstep := hwk.step
  cases hstep with
  | @start w₁ o₁ M₁ parked b ho₁ hu₁ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    have hr0 : r = ⟨w₁, M₁, [w₁], markWorklistInline, [], [], false, parked, b, none⟩ := by
      have : r ∈ s'.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hbc⟩
      rw [hmk, List.filter_append, hnil] at this
      simp only [List.nil_append, List.mem_filter, List.mem_singleton] at this
      exact this.1
    subst hr0
    subst hrw
    exact ⟨o₁, ho₁, hu₁⟩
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

/-- **A fast-path mark's segment is the empty one**: from an idle,
laid-out state of the discipline at the call state `s`, a mark segment at
a root on the fast path (`CallState.FastMark`) leaves the state as it is;
the call's walk would start at an object at an unshared count
(`OwnStepM.start_unshared`), which a scalar (no object,
`RunState.Laid.scalar_none`) and a shared root are not. -/
theorem MarkSegmentR.fast {Pw : Nat → Prop} {R : RelyStep} {w : Nat} {reqs : List Nat}
    {σ τ : RunState} {s : CallState} (h : MarkSegmentR A Ψ Q₀ Q hf R w reqs σ τ)
    (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (hA : σ.At s) (hw : s.FastMark w) : τ = σ := by
  obtain ⟨hidle, -, ⟨-, -, e, -⟩ | ⟨_, _, _, _, _, _, s₀, _, hst, hb₀, hrw, -, -, -⟩⟩ := h
  · exact e
  · exfalso
    obtain ⟨o₁, ho₁, hu₁⟩ := hst.start_unshared hd.inv hidle hb₀ hrw
    rcases hw with hs | ⟨o, ho, hu⟩
    · rw [hl.scalar_none hs] at ho₁; cases ho₁
    · rw [hA.view, ho] at ho₁; cases ho₁; rw [hu] at hu₁; cases hu₁

/-- **A fast-path mark is in the mark domain**: a scalar is; a shared
root's `MarkSet` is empty (each member's root an object at an unshared
count, `MarkSet.sound`). -/
theorem CallState.FastMark.markDom {σ : RunState} {s : CallState} {w : Nat} (hA : σ.At s)
    (hw : s.FastMark w) : MarkDom Q₀ σ.g.V.heap w := by
  rcases hw with hs | ⟨o, ho, hu⟩
  · exact .inl hs
  · refine .inr fun M hM x hx => ?_
    obtain ⟨o', ho', hu'⟩ := (hM.sound x hx).root_live
    rw [hA.view, ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'

/-- **What a restart carries, after a ref exchange**, at its lifted next
state: the exchange changes no count, so the globals stay rooted (the
deletion list is the run state's), what the call reads of `Q₀` stays at
most at count 0, and every count in range; the ref keeps its allocator
block (a ref's backing is a block at its address, whatever its body,
`allocBacked_iff`); and what the call reads after the exchange it read
before: a reference it gained is the old word, in the ref's slot, which
it reads, and the ref's new slot is a reference it held. -/
theorem RestartOK.refSwap {σ : RunState} {s t : CallState} {k : RefOp} {x : Nat}
    (hJ : RestartOK Q₀ hf G σ s) (he : RefSwapEffect A G k s x t) :
    RestartOK Q₀ hf G (σ.liftIn [] t σ.g.raw σ.g.resv) t := by
  have hx := he.reads
  unfold CallState.Reads at hx
  obtain ⟨o, size, v, v', rd', -, ho, hob, -, -, hheld, -, -, rfl⟩ := he
  have hH : ∀ c o', (s.view.heap.set x (o.1, .sealed .ref size [v'])) c = some o' →
      ∃ o₀, s.view.heap c = some o₀ ∧ o'.1 = o₀.1 ∧ (c ≠ x → o' = o₀) := by
    intro c o' hc
    by_cases e : c = x
    · subst e; simp [LeanHeap.set] at hc; subst hc; exact ⟨o, ho, rfl, fun h => absurd rfl h⟩
    · simp [LeanHeap.set, e] at hc; exact ⟨o', hc, rfl, fun _ => rfl⟩
  refine ⟨fun g hg => ?_, fun c hc hq o' ho' => ?_, fun c o' hc => ?_, fun c o' hc h0 => ?_⟩
  · rcases hJ.roots g hg with h | ⟨⟨o₀, ho₀, h0⟩, hD⟩
    · exact .inl h
    · refine .inr ⟨?_, hD⟩
      by_cases e : g = x
      · subst e; rw [ho] at ho₀; cases ho₀
        exact ⟨(o.1, .sealed .ref size [v']), by simp [LeanHeap.set], h0⟩
      · exact ⟨o₀, by simp [LeanHeap.set, e, ho₀], h0⟩
  · obtain ⟨o₀, ho₀, e1, -⟩ := hH c o' ho'
    rw [e1]
    refine hJ.protect c ?_ hq o₀ ho₀
    clear hq ho₀ ho' e1
    unfold CallState.Reads at hc ⊢
    induction hc with
    | @root r hr =>
      rcases hr with hr | hg
      · by_cases hs0 : 0 < s.held r
        · exact .root (.inl hs0)
        · have hr' : 0 < s.held r + o.2.refs.count r - (ObjBody.sealed .ref size [v']).refs.count r := hr
          have : 0 < o.2.refs.count r := by omega
          exact .edge hx ho (List.count_pos_iff.mp this)
      · exact .root (.inr hg)
    | @edge y z oy _ hy hmem ih =>
      by_cases e : y = x
      · subst e; simp [LeanHeap.set] at hy; subst hy
        have hc := hheld z
        have hp : 0 < (ObjBody.sealed .ref size [v']).refs.count z := List.count_pos_iff.mpr hmem
        exact .root (.inl (by omega))
      · simp [LeanHeap.set, e] at hy; exact .edge ih hy hmem
  · obtain ⟨o₀, ho₀, e1, -⟩ := hH c o' hc
    rw [e1]; exact hJ.ranges c o₀ ho₀
  · by_cases e : c = x
    · subst e
      simp [LeanHeap.set] at hc; subst hc
      have hb := hJ.backed c o ho h0
      rw [allocBacked_iff, hob] at hb
      rw [allocBacked_iff]
      simpa [ObjBody.someBlock] using hb
    · obtain ⟨o₀, ho₀, -, hne⟩ := hH c o' hc
      rw [hne e] at h0 ⊢
      exact (hJ.backed c o₀ ho₀ h0).mono_blocks fun n hn => hn

variable {E : RuntimeEnv A} {Fin : RunState → CallState → Prop} {R : RelyStep}

/-- **The restarts of a run with ref exchanges and fast-path marks,
built, for a premise `I` of the run's first state that idles the states
the lift passes through** (IRUN-BUILD-2a): `IRun.iRestartsRLe_ownEnvI` for every
event kind, each mark on the fast path (`CallState.FastMark`) and each
ref exchange in its domain (`SwapReadyDom`). The first state `σ` is
idle when `I` holds, and idle outright when any event is not another
thread's change (`hidle`, even if such changes come first); idleness is
then kept at each state an event follows (neither an operation nor
another thread's change nor a fast mark changes the call's markings). A fast mark's segment is the empty one
(`MarkSegmentR.fast`), its view and bytes the state's (`IRun.mark`), and
it is in the mark domain (`CallState.FastMark.markDom`); an exchange
keeps what a restart carries (`RestartOK.refSwap`), its ref outside
`Q₀` (asked at a nonpositive count, `RestartOK.protect` at a positive
one), its globals rooted (`RestartOK.roots`). -/
theorem IRun.iRestartsRLe_fast_ofDomI {Pw : Nat → Prop} {I : Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u) :
    (∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (I → τ.g.CallIdle) → Fin τ u) →
    CallEvent.MarksAll CallState.FastMark s evs →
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
    obtain ⟨rfl, rfl⟩ := hfast hw
    refine ⟨hw.markDom hA, fun τ hS _ _ _ _ _ _ => ?_⟩
    obtain rfl := hS.fast hd hl hA hw
    exact ⟨fun _ _ _ => hJ.liftAtLe hd hl hA htop, ih hFin hfa' hsw hA hd hl ht hJ hi (fun _ => hσ)⟩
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

/-- **The restarts of a run with ref exchanges and fast-path marks,
built** (IRUN-BUILD-2a): `IRun.iRestartsRLe_fast_ofDomI` at `I` the
idleness of `σ`, from a run state `σ` idle when any event is not another
thread's change (`hidle`, even if such changes come first), `Fin` at
every state at its last call state carrying what the run carries to its
end (`hFin`: of the discipline, laid out, with well-formed tokens,
carrying `RestartOK`, and idle if `σ` is; every such state, reached or
not). -/
theorem IRun.iRestartsRLe_fast_ofDom {Pw : Nat → Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hfa : CallEvent.MarksAll CallState.FastMark s evs)
    (hsw : CallEvent.SwapsAll (SwapReadyDom A Ψ Q₀ Q Pw hf G) s evs) {σ : RunState}
    (hFin : ∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (σ.g.CallIdle → τ.g.CallIdle) → Fin τ u)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    IRestartsRLe A Ψ Q₀ Q Pw hf R G Fin σ s evs :=
  IRun.iRestartsRLe_fast_ofDomI hR hQ₀ htop h hFin hfa hsw hA hd hl ht hJ id hidle

/-- **A run with ref exchanges and fast-path marks lifts**
(IRUN-BUILD-2a): `IRun.iLiftsRLe` with neither its `LiftAtLe` premise
nor its `IRestartsRLe` one, from `IRun.iRestartsRLe_fast_ofDom`'s premises;
its raw blocks packable in a profile no wider than `2 ^ 48`. -/
theorem IRun.iLiftsRLe_fast_ofDom {Pw : Nat → Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hfa : CallEvent.MarksAll CallState.FastMark s evs)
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
    (IRun.iRestartsRLe_fast_ofDom hR hQ₀ htop h hfa hsw hFin hA hd hl ht hJ hidle)
  have hp : b ∈ σ.g.V.pending := by rw [hA.view]; exact hC.raw_pending b hb
  obtain ⟨hn, hok, -⟩ := hl.2.2.1 b hp
  exact AddrProfile.packable_of_le htop hn hok.rangeOK

/-- A run's exchanges are its effects (`IRun.refSwap`): a condition on
each exchange of a run gives any condition it gives with the exchange's
effect. -/
theorem IRun.swapsAll_of {P P' : CallState → RefOp → Nat → CallState → Prop}
    (hP : ∀ s k x t, RefSwapEffect A G k s x t → P s k x t → P' s k x t)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hp : CallEvent.SwapsAll P s evs) : CallEvent.SwapsAll P' s evs := by
  induction h with
  | nil => trivial
  | own _ _ ih => exact ih hp
  | env _ ih => exact ih hp
  | mark _ _ _ _ _ _ ih => exact ih hp
  | refSwap he _ ih => exact ⟨hP _ _ _ _ he hp.1, ih hp.2⟩

/-- **An exchange's domain from what it leaves the call**: REFST's core
(`RefSwapEffect.refSwapDom`) at each state `SwapReady` asks. -/
theorem SwapReady.dom {Pw : Nat → Prop} {s t : CallState} {k : RefOp} {x : Nat}
    (he : RefSwapEffect A G k s x t) (h : SwapReady A Ψ Q₀ Q Pw hf G s k x t) :
    SwapReadyDom A Ψ Q₀ Q Pw hf G s k x t := by
  refine ⟨h.1, fun σ hA hd hl ht hJ hidle => ?_⟩
  have hr := h.2 σ hA hd hl ht hJ hidle
  exact RefSwapEffect.refSwapDom he hA hd hidle hJ.roots hr.hself hr.hput hr.hkeep hr.hupd

/-- **An exchange's domain gives what it leaves the call**: the converse
of `SwapReady.dom`, through REFST's `RefSwapEffect.residuals_of_refSwapDom`;
so `SwapReady` is `SwapReadyDom` at an exchange's effect, the residuals
exactly what the core leaves. -/
theorem SwapReady.of_dom {Pw : Nat → Prop} {s t : CallState} {k : RefOp} {x : Nat}
    (he : RefSwapEffect A G k s x t) (h : SwapReadyDom A Ψ Q₀ Q Pw hf G s k x t) :
    SwapReady A Ψ Q₀ Q Pw hf G s k x t := by
  refine ⟨h.1, fun σ hA hd hl ht hJ hidle => ?_⟩
  obtain ⟨hself, hput, hkeep, hupd⟩ :=
    RefSwapEffect.residuals_of_refSwapDom he hA hd hidle hJ.roots (h.2 σ hA hd hl ht hJ hidle)
  exact ⟨hself, hput, hkeep, hupd⟩

/-- **The restarts of a run with ref exchanges and fast-path marks,
built** (IRUN-BUILD-2a): `IRun.iRestartsRLe_fast_ofDom` with each
exchange's domain from what it leaves the call (`SwapReady`). -/
theorem IRun.iRestartsRLe_fast {Pw : Nat → Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hfa : CallEvent.MarksAll CallState.FastMark s evs)
    (hsw : CallEvent.SwapsAll (SwapReady A Ψ Q₀ Q Pw hf G) s evs) {σ : RunState}
    (hFin : ∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (σ.g.CallIdle → τ.g.CallIdle) → Fin τ u)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    IRestartsRLe A Ψ Q₀ Q Pw hf R G Fin σ s evs :=
  IRun.iRestartsRLe_fast_ofDom hR hQ₀ htop h hfa
    (h.swapsAll_of (fun _ _ _ _ he hp => SwapReady.dom he hp) hsw) hFin hA hd hl ht hJ hidle

/-- **A run with ref exchanges and fast-path marks lifts**
(IRUN-BUILD-2a): `IRun.iLiftsRLe_fast_ofDom` with each exchange's domain
from what it leaves the call (`SwapReady`). -/
theorem IRun.iLiftsRLe_fast {Pw : Nat → Prop}
    (hR : ∀ c p σ σ', R c p σ σ' → OtherStepP A Ψ Q Pw hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ'))
    (hQ₀ : ∀ a, Q₀ a → Q a) (htop : A.top ≤ 2 ^ 48)
    {s u : CallState} {evs : List CallEvent} (h : IRun E G s evs u)
    (hfa : CallEvent.MarksAll CallState.FastMark s evs)
    (hsw : CallEvent.SwapsAll (SwapReady A Ψ Q₀ Q Pw hf G) s evs) {σ : RunState}
    (hFin : ∀ τ : RunState, DisciplineP Q Pw hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At u →
      RestartOK Q₀ hf G τ u → (σ.g.CallIdle → τ.g.CallIdle) → Fin τ u)
    (hA : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK)
    (hJ : RestartOK Q₀ hf G σ s)
    (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle) :
    ILiftsR A Ψ Q₀ Q Pw hf R G Fin σ s evs :=
  IRun.iLiftsRLe_fast_ofDom hR hQ₀ htop h hfa
    (h.swapsAll_of (fun _ _ _ _ he hp => SwapReady.dom he hp) hsw) hFin hA hd hl ht hJ hidle

end Fast

end LeanObjectModel
