/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnStepS
public import LeanObjectModel.RelyAccounting

/-!
# A call's run among other threads, its checked increments split (OPSPLIT 3, part 2)

`GRunS A Ψ Q₀ Q P tid hf W tr` is a traced run (`TRun`, the trace `tr`
labelling each step the call's or another thread's) of the call's own
steps with its checked increments split (`OwnStepS`, the call being
thread `tid`) and the other threads' (`OtherStepT`), with an explicit
sequencing witness (`GRunS.Seq`) for what the runtime's sequencing of the
call's own code adds (`GRunS.grun` forgets the trace, to a `GRun`):
- **the call's writers are its own starts.** The index `W` is the
  destinations of the edge writers in flight that are the call's. An own
  step's writers are those of `W` and those it starts (`GState.callW`: a
  writer in flight after the step at a destination with no writer before
  it, the destination a fresh block private to the starting thread,
  `EdgeWriter.WF`); another thread's step leaves the call's writers alone
  (`OtherStepT.callWriters` at `W`) and adds none to `W`; a finished
  writer leaves `W`. No writer is the call's but by the call's own step,
  so an address another thread's writer used, freed and handed to the
  call for a writer of its own is the call's only from that start;
- **a passed test is followed by its add** (`seqCheck`): while a record
  `.staleCheck tid a` of the call is in flight, the call's next own step
  retires it (`OwnStepS.land`, `OwnStepS.writerLand`): `lean_inc_ref_n`
  runs its test and add with no other code of the call between, and only
  other threads' steps come between them (`OtherStepT.callChecks`);
- **a copy runs to its end** (`seqWriter`): while one of the call's
  writers is in flight, the call's own steps change the operations in
  flight (its writer's steps, the checks and landings of its slots):
  `lean_copy_expand_array` and a fill run with no other code of the call
  between their steps. An over-approximation, sound for the rely: such a
  step may be a check and landing of another address, or of another of
  the call's writers, which the runtime's copy loop does not interleave.
- **a slot's check lands in a writer** (`seqSlot`): while one of the
  call's writers is in flight, a check of the call's is one of a slot's,
  and the own step retiring it advances the call's writers (`writerLand`),
  not a direct add (`OwnStepS.land`, which leaves the writers as they are).
  Which writer is not fixed: the record names none and `seqSlot` asks only
  that the writers change, so with two of the call's writers owing slots
  to the same target either may land it (an over-approximation, sound for
  the rely).
- **a sized adoption is its writer's** (`GRunS.SeqT`, below; not in
  `GRunS.Seq`): after the call adopts an empty array with its size word
  ahead, its next own step starts a writer there of that size
  (`GRunS.AdoptTie`).

The entry index is the run's argument; `GRunS.EntryOK` states what it is
(the destinations of writers in flight, each once), and a run from a state
with none of the call's writers starts at `W = []`. `GRunS` does not ask
`EntryOK`: the attribution is exact when the entry index is truthful and
complete (every writer of the call's in flight at entry, no other
thread's: a caller's account `EntryOK` cannot check) and the live writers'
destinations are distinct (`PendingEdgesWF`'s, part of the discipline;
`callPark` sums every writer at a destination of `W`).

The definitions are trusted (docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- **The call's writers after its own step** (trusted, docs/TRUST.md;
OPSPLIT 3): the destinations of the writers in flight after the step that
were the call's before it (`W`) or that the step started (no writer in
flight before it at that destination). -/
def GState.callW (W : List Nat) (g g' : GState) : List Nat :=
  (g'.writers.map (·.dst)).filter fun d => decide (d ∈ W ∨ d ∉ g.writers.map (·.dst))

/-- **The call's writers after another thread's step** (trusted,
docs/TRUST.md; OPSPLIT 3): those of `W` still in flight. -/
def GState.keepW (W : List Nat) (g' : GState) : List Nat :=
  (g'.writers.map (·.dst)).filter fun d => decide (d ∈ W)

/-- **The call's own step, some attribution of its writers** (trusted,
docs/TRUST.md; OPSPLIT 3): an `OwnStepS` step for some set of the call's
writers; the run's sequencing witness (`GRunS.Seq`) fixes which. -/
def OwnStepSAny (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop :=
  ∃ (cw : Nat → Prop) (_ : DecidablePred cw), OwnStepS A Ψ Q₀ Q tid cw hf c p s s'

/-- **The other threads' step, some attribution of the call's writers**
(trusted, docs/TRUST.md; OPSPLIT 3): an `OtherStepT` step for some set of
the call's writers; the run's sequencing witness fixes which. -/
def OtherStepTAny (A : AddrProfile) (Ψ : RetPolicy) (Q P : Nat → Prop) (tid : Nat) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop :=
  ∃ cw : Nat → Prop, OtherStepT A Ψ Q P tid cw hf c p s s'

/-- **The run's sequencing witness** (trusted, docs/TRUST.md; OPSPLIT 3):
along the trace `tr` from `s`, with `W` the destinations of the call's
writers in flight, each step is the module docstring's: an own step an
`OwnStepS` one with the call's writers those of `W` and those it starts
(`GState.callW`), retiring a check of the call's in flight
(`seqCheck`), changing the operations in flight while one of the
call's writers is (`seqWriter`), and retiring a check then by advancing
the call's writers (`seqSlot`); another thread's an `OtherStepT` one
leaving the call's writers, `W`, alone, `W` after it those still in
flight (`GState.keepW`). -/
inductive GRunS.Seq (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) :
    List Nat → RunState → List RunStep → Prop
  | done (W : List Nat) (s : RunState) : GRunS.Seq A Ψ Q₀ Q P tid hf W s []
  | own {W : List Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep}
      (step : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s₁.g) hf c p s s₁)
      (seqCheck : ∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
        s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a))
      (seqWriter : (∃ w ∈ s.g.writers, w.dst ∈ W) → s₁.g.pend ≠ s.g.pend)
      (seqSlot : (∃ w ∈ s.g.writers, w.dst ∈ W) → (∃ a, 0 < s.g.pend.count (.staleCheck tid a)) →
        s₁.g.writers ≠ s.g.writers)
      (rest : GRunS.Seq A Ψ Q₀ Q P tid hf (s.g.callW W s₁.g) s₁ tr) :
      GRunS.Seq A Ψ Q₀ Q P tid hf W s (⟨true, c, p, s₁⟩ :: tr)
  | env {W : List Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep}
      (step : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s₁)
      (rest : GRunS.Seq A Ψ Q₀ Q P tid hf (s₁.g.keepW W) s₁ tr) :
      GRunS.Seq A Ψ Q₀ Q P tid hf W s (⟨false, c, p, s₁⟩ :: tr)

/-- **A run of a call among other threads, increments split** (trusted,
docs/TRUST.md; OPSPLIT 3): the module docstring. A traced run (`TRun`) of
the call's own steps and the other threads', each for some attribution of
the call's writers, with its sequencing witness (`GRunS.Seq`) from the
entry index `W`; as `TRun`, it accumulates the references the call's own
steps consume and produce. -/
def GRunS (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (W : List Nat) (tr : List RunStep) (c p : Nat → Nat) (s s' : RunState) : Prop :=
  TRun (OwnStepSAny A Ψ Q₀ Q tid hf) (OtherStepTAny A Ψ Q P tid hf) tr c p s s' ∧
    GRunS.Seq A Ψ Q₀ Q P tid hf W s tr

/-- Forgetting the trace: a `GRunS` run is a `GRun` over its step relations. -/
theorem GRunS.grun {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
    {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState} (h : GRunS A Ψ Q₀ Q P tid hf W tr c p s s') :
    GRun (OwnStepSAny A Ψ Q₀ Q tid hf) (OtherStepTAny A Ψ Q P tid hf) c p s s' :=
  h.1.grun

/-- The sequencing witness alone gives the traced run's steps: a trace
with a witness from `s` to its last state, and the references it
accumulates, is a `GRunS` run. -/
theorem GRunS.Seq.tRun {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (h : TRun (fun _ _ _ _ => True) (fun _ _ _ _ => True) tr c p s s')
    (hs : GRunS.Seq A Ψ Q₀ Q P tid hf W s tr) : GRunS A Ψ Q₀ Q P tid hf W tr c p s s' := by
  refine ⟨?_, hs⟩
  induction h generalizing W with
  | done s => exact .done s
  | own _ _ ih =>
    cases hs with
    | own step _ _ _ rest => exact .own ⟨_, inferInstance, step⟩ (ih rest)
  | env _ _ ih =>
    cases hs with
    | env step rest => exact .env ⟨_, step⟩ (ih rest)

/-- **The entry index** (trusted, docs/TRUST.md; OPSPLIT 3): `W` names
writers in flight at the run's entry, each destination once. Which of
those are the call's is the caller's account (a writer the call started
before the run, its destination private to the call, `EdgeWriter.WF`);
a run entered with none of the call's writers in flight has `W = []`. -/
def GRunS.EntryOK (W : List Nat) (s : RunState) : Prop :=
  W.Nodup ∧ ∀ d ∈ W, d ∈ s.g.writers.map (·.dst)

theorem GRunS.entryOK_nil (s : RunState) : GRunS.EntryOK [] s :=
  ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

/-! ### The projection to the legacy run -/

/-- The call's split steps (`OwnStepS`'s arms with no `OwnStepM`
counterpart): a check opened, a checked landing, a stale skip, a writer's
step, a writer's settling, an adoption of an empty array encoded but
for its size word, already the size a writer of it will fill
(`OwnStepS.alloc`'s widened `reads`), and a step of the call's get window
(`OwnStepS.get`: a `PendStepX` step at the window's global labels, not the
call's, with the call's window open at one end). -/
def OwnStepS.Split (A : AddrProfile) (tid : Nat) (c p : Nat → Nat) (s s' : RunState) : Prop :=
  (∃ a, s'.g.pend = .staleCheck tid a :: s.g.pend) ∨ (∃ a n, CheckedLand A tid a n s.g s'.g) ∨
    (∃ a n, StaleSkip A a n s.g s'.g) ∨ PendStepX A c p s.g s'.g ∨
    (∃ w a k, WriterSettle A w a k s.g s'.g) ∨ (∃ w a k, WriterLand A tid w a k s.g s'.g) ∨
    (AllocStep A c p s.g s'.g ∧ ∃ x o cap, s.g.V.heap x = none ∧ s'.g.V.heap x = some o ∧
      o.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt s'.g.rd (x + Layout.offSize) n) ∧
      ¬ (ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o)) ∨
    ((s.callWin.isSome ∨ s'.callWin.isSome) ∧ ∃ cg pg, PendStepX A cg pg s.g s'.g)

/-- An allocator step that adds an object is an adoption: it keeps the
bytes, and with any bytes in their place, the same on both sides, it is
one still. -/
theorem AllocStep.withRd {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') {x : Nat}
    {o : Obj} (hx : s.V.heap x = none) (hx' : s'.V.heap x = some o) :
    s'.rd = s.rd ∧ ∀ r : ByteReader, AllocStep A c p { s with rd := r } { s' with rd := r } := by
  cases h with
  | alloc _ _ _ hV => rw [hV] at hx'; exact absurd (hx'.symm.trans hx) (by simp)
  | reserve _ _ hV => rw [hV] at hx'; exact absurd (hx'.symm.trans hx) (by simp)
  | init _ _ _ _ hV => rw [hV] at hx'; exact absurd (hx'.symm.trans hx) (by simp)
  | free _ _ hV => rw [hV] at hx'; exact absurd (hx'.symm.trans hx) (by simp)
  | @retire _ _ a _ _ _ _ _ _ _ hV =>
    rw [hV] at hx'
    by_cases e : x = a
    · subst e; simp [AllocView.retire, LeanHeap.erase] at hx'
    · simp [AllocView.retire, LeanHeap.erase, e, hx] at hx'
  | adopt h1 h2 h3 h4 h5 h6 hV hrd h9 h10 h11 h12 h13 h14 h15 =>
    exact ⟨hrd, fun _ => .adopt h1 h2 h3 h4 h5 h6 hV rfl h9 h10 h11 h12 h13 h14 h15⟩

/-- An allocator step adds at most one object. -/
theorem AllocStep.new_unique {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s')
    {x y : Nat} {o o' : Obj} (hx : s.V.heap x = none) (hx' : s'.V.heap x = some o)
    (hy : s.V.heap y = none) (hy' : s'.V.heap y = some o') : y = x := by
  have px : p = single x := by
    rcases h.heap x with e | ⟨-, _, -, -, -, e⟩ | ⟨_, e, -⟩
    · rw [e, hx] at hx'; cases hx'
    · exact e
    · rw [hx] at e; cases e
  have py : p = single y := by
    rcases h.heap y with e | ⟨-, _, -, -, -, e⟩ | ⟨_, e, -⟩
    · rw [e, hy] at hy'; cases hy'
    · exact e
    · rw [hy] at e; cases e
  have := congrFun (px.symm.trans py) x
  by_cases e : x = y
  · exact e.symm
  · simp [single, e] at this

/-- A partial checked landing of an edge writer's outstanding slots. -/
def PartialWriterLand (A : AddrProfile) (s s' : RunState) : Prop :=
  ∃ t w a k, k < w.out.length ∧ WriterLand A t w a k s.g s'.g

/-- A step of a trace from `s`, by position: the `pre`-th, whose state
before is the last of `s` and `pre`'s, of kind `b`, meeting `R`. -/
def TraceHas (s : RunState) (tr : List RunStep) (b : Bool)
    (R : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop) : Prop :=
  ∃ pre st tail, tr = pre ++ st :: tail ∧ st.own = b ∧
    R st.c st.p ((s :: pre.map RunStep.post).getLast (List.cons_ne_nil _ _)) st.post

theorem TraceHas.cons {s : RunState} {st : RunStep} {tr : List RunStep} {b : Bool}
    {R : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} (h : TraceHas st.post tr b R) :
    TraceHas s (st :: tr) b R := by
  obtain ⟨pre, st', tail, e, hb, hR⟩ := h
  refine ⟨st :: pre, st', tail, by rw [e]; rfl, hb, ?_⟩
  simp only [List.map_cons, List.getLast_cons_cons]
  exact hR

/-- **An own step that is not split is a legacy one** (`OwnStepM`): `prim`
over `EnvPrimX` is `OwnStepM.prim` over `EnvPrim`, the other legacy arms
are `OwnStepM`'s. -/
theorem OwnStepS.toM {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop}
    [DecidablePred cw] {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') :
    OwnStepM A Ψ Q₀ Q hf c p s s' ∨ OwnStepS.Split A tid c p s s' := by
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact .inl (.prim step.envPrim stQ consumed mine access mineTok hfTok idle)
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o
    · exact .inl (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend)
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨step, ?_⟩)))))))
      refine Classical.byContradiction fun hn => hr fun x o hx hx' => ?_
      rcases reads x o hx hx' with h | ⟨cap, _, hb, hsz, -⟩
      · exact h
      · exact Classical.byContradiction fun hno => hn ⟨x, o, cap, hx, hx', hb, hsz, hno⟩
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact .inl (.update step own priv consumed mine mineTok hfTok idle keeps)
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact .inl (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok
      hfTok idle pend)
  | refx h => exact .inl (.refx h)
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact .inl (.walk step others calls one mine mineTok hfTok c0 p0)
  | check _ rec => exact .inr (.inl ⟨_, rec⟩)
  | land step => exact .inr (.inr (.inl ⟨_, _, step⟩))
  | staleSkip step => exact .inr (.inr (.inr (.inl ⟨_, _, step⟩)))
  | writer step => exact .inr (.inr (.inr (.inr (.inl step))))
  | get h =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨?_, h.step⟩)))))))
    rcases h.phase with ⟨-, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
  | writerSettle step => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, step⟩)))))
  | writerLand step => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, step⟩))))))

/-- **The projection to the legacy run** (`GRun` over `OwnStepM` and
`OtherStepP`): a `GRunS` run whose states' writers are off the deletion
list and reserved by no marking (`EdgeWriter.WF`'s `notD`, `notReserved`)
is a legacy run with the same references consumed and produced, unless
the trace has a step with no legacy image: one of the call's split steps
(`OwnStepS.Split`), or another thread's partial writer landing
(`PartialWriterLand`). These are the edges the projection does not carry,
exactly; it is a one-way guarantee: such a step may have a legacy image
too (a stale skip at a count already frozen is also an `OwnStepM.prim`'s
skip), which the projection does not use. -/
theorem GRunS.legacy {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (h : GRunS A Ψ Q₀ Q P tid hf W tr c p s s')
    (hwf : ∀ u ∈ s :: tr.map RunStep.post, ∀ w ∈ u.g.writers, w.dst ∉ u.g.D ∧ ¬ u.g.Reserved w.dst) :
    GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q P hf) c p s s' ∨
      TraceHas s tr true (fun c p u u' => OwnStepS.Split A tid c p u u') ∨
      TraceHas s tr false (fun _ _ u u' => PartialWriterLand A u u') := by
  obtain ⟨ht, -⟩ := h
  induction ht with
  | done s => exact .inl (.done s)
  | @own tr c p c' p' s s₁ s₂ hs _ ih =>
    have hwf' : ∀ u ∈ s₁ :: tr.map RunStep.post, ∀ w ∈ u.g.writers,
        w.dst ∉ u.g.D ∧ ¬ u.g.Reserved w.dst :=
      fun u hu => hwf u (List.mem_cons_of_mem _ hu)
    obtain ⟨cw, _, hs⟩ := hs
    rcases hs.toM with hm | hsp
    · rcases ih hwf' with hr | hr | hr
      · exact .inl (.own hm hr)
      · exact .inr (.inl (TraceHas.cons (st := ⟨true, c, p, s₁⟩) hr))
      · exact .inr (.inr (TraceHas.cons (st := ⟨true, c, p, s₁⟩) hr))
    · exact .inr (.inl ⟨[], ⟨true, c, p, s₁⟩, tr, rfl, rfl, hsp⟩)
  | @env tr c p c' p' s s₁ s₂ hs _ ih =>
    have hwf' : ∀ u ∈ s₁ :: tr.map RunStep.post, ∀ w ∈ u.g.writers,
        w.dst ∉ u.g.D ∧ ¬ u.g.Reserved w.dst :=
      fun u hu => hwf u (List.mem_cons_of_mem _ hu)
    obtain ⟨cw, hs⟩ := hs
    rcases hs.legacy (hwf s List.mem_cons_self) with hP | ⟨s₂', -, hP₁, hP₂, -⟩ | hpart
    · rcases ih hwf' with hr | hr | hr
      · exact .inl (.env hP hr)
      · exact .inr (.inl (TraceHas.cons (st := ⟨false, c, p, s₁⟩) hr))
      · exact .inr (.inr (TraceHas.cons (st := ⟨false, c, p, s₁⟩) hr))
    · rcases ih hwf' with hr | hr | hr
      · exact .inl (.env hP₁ (.env hP₂ hr))
      · exact .inr (.inl (TraceHas.cons (st := ⟨false, c, p, s₁⟩) hr))
      · exact .inr (.inr (TraceHas.cons (st := ⟨false, c, p, s₁⟩) hr))
    · exact .inr (.inr ⟨[], ⟨false, c, p, s₁⟩, tr, rfl, rfl, hpart⟩)

/-! ## The call's sized adoptions tied to their writers (OP3-OWN-CHECK-TIE)

`OwnStepS.alloc`'s widened `reads` adopts an empty array with its size
word already the size a writer of it will fill (`lean_alloc_array` writes
the final `m_size` before the first element's store, lean.h:1047-1052),
and the writer's start writes the word again (`PendStepX.start`), so a
step alone does not tie the word to a writer. In the runtime the array
`lean_alloc_array` returns is the one the copy or fill loop then writes,
and the call's code between them writes only its header (a copy's
linearity mark, object.cpp:2431) and reads the source (the exclusivity
test, object.cpp:2435) (`lean_mk_array`, object.cpp:2402-2422, the
allocation at 2410; `lean_copy_expand_array`, object.cpp:2424-2446, the
allocation at 2430): the model keeps the block raw through those writes
(`AllocStep.init`) and adopts it just before the writer's start, so the
adoption and the start are the call's consecutive own steps. `GRunS.SeqT` is `GRunS.Seq` with that tie
(`GRunS.AdoptTie`): after an own step adopts `x` with its size word at
`n` (`GState.AdoptsAhead`), the call's next own step (`RunStep.NextOwn`)
starts a writer at `x` of size `n`, only other threads' steps between;
and each own step starting a writer, of any size, 0 included, finds its
size word already at that size (`GState.StartsSized`): every writer's
array is born with its size (`lean_alloc_array` writes `m_size` as it
allocates, lean.h:1050), so the call's split copy or fill is adopted with
its word ahead at the writer's size just before its start (or, at size 0,
as an encoded empty array, its word 0). `GRunS.Seq`, which asks neither, is the documented
over-approximation: a run may adopt an empty array of capacity 1 with its
word at 1 and then start a copy of size 0 into it
(`OP3Writers.seqT_wrong_size`), or adopt it encoded, its word 0, and then
start a fill of size 1, the start writing the word
(`OP3Writers.reuse_not_seqT`). The correspondence of `Seq` to the legacy
run (`GRunS.legacy`) stays on `Seq`. `SeqT` is the faithful sequencing,
and every theorem about `Seq` applies to a `SeqT` run
(`GRunS.SeqT.toSeq`). -/

/-- **An adoption with its size word ahead** (trusted, docs/TRUST.md;
OPSPLIT 3): `x` absent before the step, after it an empty array of
capacity `cap` whose size word reads `n`, `0 < n ≤ cap`, `n < 2 ^ 64`
(a word reads modulo `2 ^ 64`, `WordAt`, so the bound makes `n` the
word's value). An empty array encoded by `ObjAt` reads 0, so only
`OwnStepS.alloc`'s widened `reads` gives this to the call's own step. -/
def GState.AdoptsAhead (g g' : GState) (x n : Nat) : Prop :=
  g.V.heap x = none ∧ (∃ h cap, g'.V.heap x = some (h, .array cap []) ∧ n ≤ cap) ∧
    0 < n ∧ n < 2 ^ 64 ∧ WordAt g'.rd (x + Layout.offSize) n

/-- **The call's next own step** (trusted, docs/TRUST.md; OPSPLIT 3):
along the trace `tr` from `s`, the other threads' steps skipped, the
call's first own step goes from a state `t` to `t'` with `P t t'`;
vacuous if the trace has no own step (a run's prefix). -/
def RunStep.NextOwn (P : RunState → RunState → Prop) : RunState → List RunStep → Prop
  | _, [] => True
  | s, ⟨true, _, _, s'⟩ :: _ => P s s'
  | _, ⟨false, _, _, s'⟩ :: tr => RunStep.NextOwn P s' tr

/-- **A writer started sized** (trusted, docs/TRUST.md; OPSPLIT 3): each
writer in flight after the step at a destination with none before it, of
any size, 0 included, finds its destination's size word already at that
size before the step (`lean_alloc_array` writes `m_size` as it allocates,
lean.h:1050, so every writer's array is born with its size: `lean_mk_array`,
`lean_alloc_array(n, n)` at object.cpp:2410; `lean_copy_expand_array`,
`lean_alloc_array(sz, cap)` at object.cpp:2430, `sz` the source's size,
object.cpp:2425, before its loop). An empty array encoded by `ObjAt` reads
0, so after such an adoption only a writer of size 0 starts; a word ahead
comes from `OwnStepS.alloc`'s widened `reads`. -/
def GState.StartsSized (g g' : GState) : Prop :=
  ∀ w ∈ g'.writers, w.dst ∉ g.writers.map (·.dst) →
    WordAt g.rd (w.dst + Layout.offSize) w.size

/-- **The call's sized adoptions and its writers' starts, tied** (trusted,
docs/TRUST.md; OPSPLIT 3): along the trace `tr` from `s`, after each own
step adopting `x` with its size word at `n` (`GState.AdoptsAhead`), the
call's next own step (`RunStep.NextOwn`) starts a writer at `x` (none in
flight there before it) at cursor 0 of size `n`; and each own step
starting a writer, of any size, 0 included, finds its size word already
at that size (`GState.StartsSized`). It does not show that the destination was adopted
inside the trace: a trace beginning after the adoption has only the
size word already written (a run cut between the adoption and the start
carries the adoption across the cut itself). -/
def GRunS.AdoptTie : RunState → List RunStep → Prop
  | _, [] => True
  | s, st :: tr =>
      (st.own = true → (∀ x n, s.g.AdoptsAhead st.post.g x n →
        RunStep.NextOwn (fun t t' => x ∉ t.g.writers.map (·.dst) ∧
          ∃ w ∈ t'.g.writers, w.dst = x ∧ w.cursor = 0 ∧ w.size = n) st.post tr) ∧
        s.g.StartsSized st.post.g) ∧
      GRunS.AdoptTie st.post tr

/-- **The run's faithful sequencing witness** (trusted, docs/TRUST.md;
OPSPLIT 3): `GRunS.Seq` with each sized adoption of the call's in the
trace tied to the writer its next own step starts, and each writer of the
call's, of any size, started on a destination whose size word is
already that size (`GRunS.AdoptTie`); it does not show that the adoption
happened inside the trace. -/
def GRunS.SeqT (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (W : List Nat) (s : RunState) (tr : List RunStep) : Prop :=
  GRunS.Seq A Ψ Q₀ Q P tid hf W s tr ∧ GRunS.AdoptTie s tr

/-- A `SeqT` witness is a `Seq` one: every theorem about `GRunS.Seq`
applies to it. -/
theorem GRunS.SeqT.toSeq {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} {s : RunState} {tr : List RunStep} (h : GRunS.SeqT A Ψ Q₀ Q P tid hf W s tr) :
    GRunS.Seq A Ψ Q₀ Q P tid hf W s tr :=
  h.1

/-- The sized adoption's size is the word's value. -/
theorem GState.AdoptsAhead.unique {g g' : GState} {x n n' : Nat} (h : g.AdoptsAhead g' x n)
    (h' : g.AdoptsAhead g' x n') : n = n' :=
  WordAt.unique h.2.2.2.2 h'.2.2.2.2 h.2.2.2.1 h'.2.2.2.1

/-- An adoption is of an address absent before: a step keeping the heap adopts none. -/
theorem GState.AdoptsAhead.heap_ne {g g' : GState} {x n : Nat} (h : g.AdoptsAhead g' x n) :
    g'.V.heap x ≠ g.V.heap x := by
  obtain ⟨h0, ⟨_, _, h1, -⟩, -⟩ := h
  rw [h0, h1]; exact fun e => nomatch e

/-- `GRunS.AdoptTie` at a step, unfolded. -/
theorem GRunS.AdoptTie.cons_iff {s : RunState} {st : RunStep} {tr : List RunStep} :
    GRunS.AdoptTie s (st :: tr) ↔
      (st.own = true → (∀ x n, s.g.AdoptsAhead st.post.g x n →
        RunStep.NextOwn (fun t t' => x ∉ t.g.writers.map (·.dst) ∧
          ∃ w ∈ t'.g.writers, w.dst = x ∧ w.cursor = 0 ∧ w.size = n) st.post tr) ∧
        s.g.StartsSized st.post.g) ∧
      GRunS.AdoptTie st.post tr :=
  Iff.rfl

/-- `GRunS.AdoptTie` across an own step. -/
theorem GRunS.AdoptTie.own {s s' : RunState} {c p : Nat → Nat} {tr : List RunStep}
    (ha : ∀ x n, s.g.AdoptsAhead s'.g x n →
      RunStep.NextOwn (fun t t' => x ∉ t.g.writers.map (·.dst) ∧
        ∃ w ∈ t'.g.writers, w.dst = x ∧ w.cursor = 0 ∧ w.size = n) s' tr)
    (hs : s.g.StartsSized s'.g) (h : GRunS.AdoptTie s' tr) :
    GRunS.AdoptTie s (⟨true, c, p, s'⟩ :: tr) :=
  GRunS.AdoptTie.cons_iff.mpr ⟨fun _ => ⟨ha, hs⟩, h⟩

/-- `GRunS.AdoptTie` across another thread's step. -/
theorem GRunS.AdoptTie.env {s s' : RunState} {c p : Nat → Nat} {tr : List RunStep}
    (h : GRunS.AdoptTie s' tr) : GRunS.AdoptTie s (⟨false, c, p, s'⟩ :: tr) :=
  GRunS.AdoptTie.cons_iff.mpr ⟨(fun e => nomatch e), h⟩

/-- A step keeping the heap adopts nothing. -/
theorem GState.AdoptsAhead.of_heap {g g' : GState} (h : g'.V.heap = g.V.heap) (x n : Nat) :
    ¬ g.AdoptsAhead g' x n := fun ha => ha.heap_ne (congrFun h x)

/-- A step after which no writer is in flight starts none. -/
theorem GState.StartsSized.of_nil {g g' : GState} (h : g'.writers = []) : g.StartsSized g' :=
  fun _ hw => by rw [h] at hw; exact absurd hw List.not_mem_nil

/-- A step keeping the writers' destinations starts none. -/
theorem GState.StartsSized.of_dst {g g' : GState}
    (h : g'.writers.map (·.dst) = g.writers.map (·.dst)) : g.StartsSized g' :=
  fun _ hw hn => absurd (h ▸ List.mem_map_of_mem (f := (·.dst)) hw) hn

end LeanObjectModel
