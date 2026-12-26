/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnNest
public import LeanObjectModel.CallLiftI
public import LeanObjectModel.CallLiftSeq

/-!
# Applications through a closure as one caller run (milestone 5)

`OwnNest.lean` nests a code's run in its caller's for one application
(`ReleaseClosure.nestRun`, `OverCall.nestRun`), the code's run a
hypothesis about any run from the code's entry. Here:

- what a run keeps of what its frame holds (`GRun.frameBody`: an object
  the caller's frame holds is there at the end, its body unchanged), so
  the closure an over-application drops after its code returns is still
  that closure (`OverCall.composeRun`), and the parts of that drop's
  domain decided at the code's entry are derived there: the closure and
  its fixed arguments are no single-threaded protected objects at the
  end when they are none at entry (a count at most 0 stays so under
  `Rely`, `Rely.pos_back`), leaving, at the code's end, the
  allocator-backing condition on all the drop can exhaust (its ledger
  condition the resumed state's discipline gives,
  `Discipline.src_of_exhausts`), the closure
  included, and the packing, task and protected-referent ones on what it
  can exhaust beyond the closure (`ResumeDropOK`);
- the code's run tied to its contract (`CodeRunsAt`): from the one
  entry the application builds for the code (the state `ReleaseEntry`
  or `OverEntry` names, from `ReleaseClosure.nestRun` or
  `OverCall.nestRun`), each successful execution of the code among other
  threads (`spec.ExecI`, among which each sequential one is, as itself,
  `CodeSpec.LegalI`), along the other threads' steps it takes
  (`IEnvSteps`, none for a sequential one), has a lifted run
  (`ILiftTrace`, a run of the callee's frame from it), and every lifted
  run of it ends at the outcome's view and bytes,
  holding the reference to its result and no storage token, with what
  the rest of the application asks at that end (`P`). It is a theorem
  (`ILiftsAt.codeRunsAt`), from the code's contract among other threads
  at that entry (`ILiftsAt`: `CodeSpec.LegalI`, and for each observed
  execution what the lift asks of its events, `ILifts`, after every other
  threads' step each event may be, with `P` at the end), by lifting the code's run among other threads' changes to steps
  of the callee's frame and the other threads' (`ILifts.trace`,
  `ILifts.fin`, `CallLiftI.lean`). A code no other thread interferes with
  (`CodeSpec.SeqI`) meets it from its sequential contract
  (`CodeLiftsAt.iLiftsAt`: `CodeSpec.Legal`, the entry's conditions for
  each observed execution with an operation, `LiftEntry`, from which
  every operation's lifted domain follows, and `P` at each lifted
  return state, `LegalRun.iLifts_entry`);
- `lean_apply_n` as one caller run (`ApplyAux.nestRun`): the scalar
  arm's drops (`DecEach.ownRun`), `fix_args` (`FixArgs.ownRun`), the
  saturated call (`ReleaseClosure.nestRun`, then the code's run) and
  the over-application (`OverCall.composeRun`, the code's run,
  `OverReturn`, then the application of the result to the rest,
  recursively), under the domains each phase asks at the states the
  composition builds (`ApplyDom`, recursive as `ApplyAux` is: the
  over-application's rest is asked at the state `OverExit` names, after
  the code run `ILiftsAt.codeRunsAt` gives), with a continuation `P`
  asked at the application's actual end (`ApplyEnd` for the scalar and
  `fix_args` arms, the code's lifted end resumed for a saturated call,
  the rest's for an over-application) and concluded there (a consumer
  that marks the result asks `ResultPrivate`, `MarkPrivate.lean`);
- the application lending the caller's objects for in-place updates
  (`ApplyAux.nestRunMut`): every run above is `GRun.callMut`'s, its own
  steps protecting `Q₀` and the other threads' steps and the discipline
  `Q`, so `ApplyDom A Ψ Q₀ Q` asks the phases' domains and the code's lift
  entry at `Q₀` alone, a phase or a code may change the count (not the
  body) of a protected object of the caller's frame outside `Q₀` (a
  lent argument dropped by the scalar arm or by a closure's code), and
  each such object is related across the application by a
  `LentRun`; every state of the run keeps the caller's references
  less the arguments (`GRun.above`), so a loan of `Q₀` kept beyond them
  stays live throughout (`ApplyAux.nestKept`); `ApplyAux.nestLoan` is
  the case `Q₀ = Q`. Other
  threads' steps inside the phases (between dispatch, `fix_args`, the
  drops, the release and `OverCall`) are not stated (queued, A3d).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## What a run keeps of what the frame holds -/

/-- An in-place update changes only the object it updates, whose body
its guard admits. -/
theorem update_keeps {Q : Nat → Prop} {c p : Nat → Nat} {g g' : GState} {y x : Nat}
    {oy oy' o o' : Obj} (hu : UpdateStep A Q c p g g' y oy oy') (ho : g.V.heap x = some o)
    (ho' : g'.V.heap x = some o') (hg : ∀ hdr, ¬ Obj.UpdateGuard (hdr, o.2)) : o'.2 = o.2 := by
  by_cases e : x = y
  · subst e
    rw [hu.obj] at ho; cases ho
    exact absurd hu.guard (hg oy.1)
  · rw [hu.heap_ne e, ho] at ho'; cases ho'; rfl

/-- An object the caller's frame holds, of a body no in-place update
touches (`Obj.UpdateGuard` fails at any header: a closure's, say),
survives a step of the call, its body unchanged: it stays held
(`Discipline.held_ge` after the step), so live, and a primitive changes
only counts of what survives it (`RCMove`); an in-place update and a
shared thunk's or ref's write change another object. The step's own checks may
protect fewer objects (`Q₀`, `GRun.callMut`'s steps). -/
theorem OwnStepM.frameBody {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hd : Discipline Q hf s) (hQ₀ : ∀ a, Q₀ a → Q a)
    (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) {x : Nat} (hx : 1 ≤ hf x) {o : Obj}
    (ho : s.g.V.heap x = some o) (hg : ∀ hdr, ¬ Obj.UpdateGuard (hdr, o.2)) :
    ∃ o', s'.g.V.heap x = some o' ∧ o'.2 = o.2 := by
  obtain ⟨-, hd', hinv', -⟩ := h.discipline_mut hQ₀ hM hd
  obtain ⟨-, o', ho'⟩ := hinv'.1.held_live (a := x) (by have := hd'.held_ge x; omega)
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · exact ⟨o', ho', hw.step.body_eq ho ho'⟩
  rcases hF.move with ⟨_, hmv⟩ | ⟨y, oy, oy', hu, -⟩ | ⟨y, oy, b, hw, hk⟩
  · exact ⟨o', ho', by rw [(hmv.2.2 x o o' ho ho').1]⟩
  · exact ⟨o', ho', update_keeps hu ho ho' hg⟩
  · by_cases e : x = y
    · subst e
      have e2 : o = oy := Option.some.inj (ho.symm.trans hw.obj)
      rcases hw.kind with ⟨size, w, hth⟩ | ⟨size, w, _, hth, -⟩ <;>
      exact absurd (show Obj.UpdateGuard ((⟨1, 0, 0, 0⟩ : ObjHdr), o.2) by
        simp [Obj.UpdateGuard, e2, hth, isUnshared]) (hg _)
    · exact ⟨o', ho', by rw [hw.heap_ne e, ho] at ho'; cases ho'; rfl⟩

/-- An object the caller's frame holds, of a body no in-place update
touches, survives another thread's step, its body unchanged
(`OtherStep.frame`: the bodies of what the caller retains are kept, but
for an in-place update, which changes another object, and a shared
ref's exchange, whose body is an update's). -/
theorem OtherStep.frameBody {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) {x : Nat} (hx : 1 ≤ hf x) {o : Obj}
    (ho : s.g.V.heap x = some o) (hg : ∀ hdr, ¬ Obj.UpdateGuard (hdr, o.2)) :
    ∃ o', s'.g.V.heap x = some o' ∧ o'.2 = o.2 := by
  obtain ⟨-, hd', hinv'⟩ := h.discipline hd
  obtain ⟨-, o', ho'⟩ := hinv'.1.held_live (a := x) (by have := hd'.held_ge x; omega)
  rcases (h.frame hd).2.2 with hb | ⟨y, oy, oy', hu, -⟩ | ⟨y, oy, b, hy, -, hH, -, -, -, hok⟩ | hps
  · rcases hb x o o' (.root hx) ho ho' with e | ⟨-, size, w, hth⟩
    · exact ⟨o', ho', e⟩
    · exact absurd (show Obj.UpdateGuard ((⟨1, 0, 0, 0⟩ : ObjHdr), o.2) by
        simp [Obj.UpdateGuard, hth, isUnshared]) (hg _)
  · exact ⟨o', ho', update_keeps hu ho ho' hg⟩
  · -- a ref's exchange changes the ref alone, and a ref's body is an update's
    by_cases e : x = y
    · subst e
      obtain ⟨size, w, hr⟩ := hok.1
      rw [hy] at ho; cases ho
      exact absurd (show Obj.UpdateGuard ((⟨1, 0, 0, 0⟩ : ObjHdr), o.2) by
        simp [Obj.UpdateGuard, hr]) (hg _)
    · refine ⟨o', ho', ?_⟩
      rw [hH] at ho'; simp only [LeanHeap.set, e, ite_false, ho, Option.some.injEq] at ho'; subst ho'; rfl
  · -- an operation in flight's step moves counts, stores into a writer's destination,
    -- which the call does not see, or writes a ref's slot, a body an update's
    refine ⟨o', ho', ?_⟩
    rcases hps.rcMove_or with hmv | ⟨w, -, -, -, hw, -, -, hne⟩ | ⟨y, hdy, size, v, v', hy, -, -, hne, -⟩ |
        ⟨t, b, ob, -, hb, -, -, hb', hne, -⟩
    · rw [(hmv.2.2 x o o' ho ho').1]
    · have hxw : x ≠ w.dst := fun e => hd.pendingEdge.hidden w
        (List.mem_filterMap.2 ⟨_, hw, rfl⟩) (e ▸ .root (.inl (by omega)))
      rw [hne x hxw, ho] at ho'; cases ho'; rfl
    · by_cases e : x = y
      · subst e; rw [hy] at ho; cases ho
        exact absurd (show Obj.UpdateGuard ((⟨1, 0, 0, 0⟩ : ObjHdr), _) by
          simp [Obj.UpdateGuard]) (hg _)
      · rw [hne x e, ho] at ho'; cases ho'; rfl
    · -- a release's commit moves its object's count alone
      by_cases e : x = b
      · subst e; rw [hb] at ho; cases ho; rw [hb'] at ho'; cases ho'; rfl
      · rw [hne x e, ho] at ho'; cases ho'; rfl

/-- **An object the caller's frame holds is kept through a call's run**:
there at the end, its body the same, when no in-place update touches
its body. The run may be `GRun.callMut`'s, its own steps protecting
fewer objects (`Q₀`). -/
theorem GRun.frameBody {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s t : RunState}
    (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s t) (hd : Discipline Q hf s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) {x : Nat}
    (hx : 1 ≤ hf x) {o : Obj} (ho : s.g.V.heap x = some o)
    (hg : ∀ hdr, ¬ Obj.UpdateGuard (hdr, o.2)) :
    ∃ o', t.g.V.heap x = some o' ∧ o'.2 = o.2 := by
  induction h generalizing o with
  | done => exact ⟨o, ho, rfl⟩
  | own hs _ ih =>
    obtain ⟨o₁, ho₁, e₁⟩ := hs.frameBody hd hQ₀ hM hx ho hg
    obtain ⟨o', ho', e'⟩ := ih (hs.discipline_mut hQ₀ hM hd).2.1 ho₁ (by rw [e₁]; exact hg)
    exact ⟨o', ho', e'.trans e₁⟩
  | env hs _ ih =>
    obtain ⟨o₁, ho₁, e₁⟩ := hs.frameBody hd hx ho hg
    obtain ⟨o', ho', e'⟩ := ih (hs.discipline hd).2.1 ho₁ (by rw [e₁]; exact hg)
    exact ⟨o', ho', e'.trans e₁⟩

/-- Under `Rely`, a protected object with a positive count after it had
the same positive count before it: a count below 0 stays below 0, any
other is unchanged (`RelyCount`). -/
theorem Rely.pos_back {Q : Nat → Prop} {held : Nat → Nat} {H H' : LeanHeap}
    (h : Rely Q held H H') {x : Nat} (hq : Q x) {o' : Obj} (ho' : H' x = some o')
    (hpos : 0 < o'.1.rc) : ∃ o, H x = some o ∧ 0 < o.1.rc := by
  obtain ⟨hsh, hc⟩ := h x hq
  cases hx : H x with
  | none => unfold SameShape at hsh; rw [hx, ho'] at hsh; cases hsh
  | some o =>
    refine ⟨o, rfl, ?_⟩
    have := (hc o o' hx ho').2
    unfold RelyCount at this
    split at this
    · omega
    · omega

/-! ## The over-application, its resumed drop's entry-decided domain derived -/

/-- What the drop of the closure `f` after its code returns asks at the
code's end (`g`) that its entry does not decide: what it can exhaust is
allocator-backed and, beyond `f`, packable and not a task; and what an
object beyond `f` it can exhaust refers to is no single-threaded
protected object. (For `f` itself, its not being a task and what it
refers to, its fixed arguments, being no single-threaded protected
objects follow from the entry: `OverCall.composeRun`; its allocator
backing does not. That no ledger entry about what the drop can exhaust is
without a source is the discipline's at the code's end,
`Discipline.src_of_exhausts`, so not asked.) -/
def ResumeDropOK (Q : Nat → Prop) (g : GState) (f : Nat) : Prop :=
  (∀ c, DropExhausts g.V.heap f c → ∀ oc, g.V.heap c = some oc →
    AllocBacked g.V c oc ∧ (c ≠ f → Packable c ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs)) ∧
  ∀ b ob, b ≠ f → DropExhausts g.V.heap f b → g.V.heap b = some ob →
    ∀ x ∈ ob.2.refs, ∀ ox, Q x → g.V.heap x = some ox → ox.1.rc ≤ 0

/-- **The over-application's phases as one caller run, the resumed
drop's entry-decided domain derived** (`OverCall.nestRun`, its `hret`
narrowed to `ResumeDropOK`): when `apply_oversat` drops a shared `f`
after the call, `f` is still the closure it was (the caller kept its
reference over the call, so the callee's frame holds it,
`GRun.frameBody`), so not a task, and what it refers to is its fixed
arguments; it and they are no single-threaded protected objects at the
code's end when they are none at entry (`hQf'`, and `hws`), a count at
most 0 staying so under `Rely` (`GRun.call`, `Rely.pos_back`). The
code's entry and the state after `OverReturn` are the ones
`OverCall.nestRun` names (`OverEntry`, `OverExit`), so that `ApplyDom`
asks its premises at those states alone. Its `OverCall` run is an idle call's, and so is the caller's run from an idle callee's run (the last conjunct). -/
theorem OverCall.composeRunIdle {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) {rf : Bool} {f : Nat}
    {hdr : ObjHdr} {fn ar : Nat} {fixed args : List Nat} {k n : Nat} {V₀ : AllocView}
    {rd₀ : ByteReader}
    (h : OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hQf : hdr.rc = 1 → ¬ Q₀ f)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧
      (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hws : hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hdrop : rf = true → hdr.rc ≠ 1 → (Q₀ f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hQf' : rf = false → hdr.rc ≠ 1 → Q₀ f → hdr.rc ≤ 0) :
    ∃ s₁ : RunState, OverEntry s rf f hdr fixed n V₀ rd₀ s₁ ∧ s₁.g.V = V₀ ∧ s₁.g.rd = rd₀ ∧
      s₁.mine = (fun q => s.mine q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      s₁.g.held = (fun q => s.g.held q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      (rf = false → ∃ K, s₁.g.L = s.g.L ++ K ∧ UntrackedSkips V₀.heap K) ∧
      s₁.g.marks = s.g.marks ∧
      s₁.hfTok = s.hfTok ∧ (rf = false → hdr.rc = 1 → s₁.mineTok (f, n)) ∧
      Discipline Q hf s₁ ∧ s₁.Laid A hf ∧ s₁.g.TokensOK ∧
      GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle) (OtherStep A Ψ Q hf)
        (fun q => if rf = true ∨ hdr.rc = 1 then single f q else 0) (argRefs fixed) s s₁ ∧
      Discipline Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))
        (s₁.callee (argRefs (fixed ++ args.take k))) ∧
      (s₁.callee (argRefs (fixed ++ args.take k))).Laid A
        (s₁.calleeHf hf (argRefs (fixed ++ args.take k))) ∧
      (∀ {c p : Nat → Nat} {t : RunState} {V₃ : AllocView} {rd₃ : ByteReader},
        GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k))))
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))) c p
          (s₁.callee (argRefs (fixed ++ args.take k))) t → t.g.CallIdle →
        OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ →
        (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q₀ t.g f) →
        ∃ σ₃ : RunState, OverExit rf f hdr n (s₁.resume (argRefs (fixed ++ args.take k)) t) V₃ rd₃ σ₃ ∧
          σ₃.g.V = V₃ ∧ σ₃.g.rd = rd₃ ∧ σ₃.hfTok = s.hfTok ∧ σ₃.g.CallIdle ∧
          σ₃.mine = (fun q => (s₁.resume (argRefs (fixed ++ args.take k)) t).mine q -
            (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0)) ∧
          GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
              ∀ q, s.mine q - single f q - argRefs (args.take k) q ≤ u₁.mine q)
            (OtherStep A Ψ Q hf)
            (fun q => (if rf = true ∨ hdr.rc = 1 then single f q else 0) + c q +
              (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0))
            (fun q => argRefs fixed q + p q) s σ₃) ∧
      ∀ {c p : Nat → Nat} {t : RunState} {V₃ : AllocView} {rd₃ : ByteReader},
        GRun (fun c p u u' => OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))
            c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))) c p
          (s₁.callee (argRefs (fixed ++ args.take k))) t → t.g.CallIdle →
        OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ →
        (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q₀ t.g f) →
        ∃ σ₃ : RunState, OverExit rf f hdr n (s₁.resume (argRefs (fixed ++ args.take k)) t) V₃ rd₃ σ₃ ∧
          σ₃.g.V = V₃ ∧ σ₃.g.rd = rd₃ ∧ σ₃.hfTok = s.hfTok ∧ σ₃.g.CallIdle ∧
          σ₃.mine = (fun q => (s₁.resume (argRefs (fixed ++ args.take k)) t).mine q -
            (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0)) ∧
          GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧ u₁.g.CallIdle) ∧
              ∀ q, s.mine q - single f q - argRefs (args.take k) q ≤ u₁.mine q)
            (OtherStep A Ψ Q hf)
            (fun q => (if rf = true ∨ hdr.rc = 1 then single f q else 0) + c q +
              (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0))
            (fun q => argRefs fixed q + p q) s σ₃ := by
  obtain ⟨s₁, hOE, hV, hrd, hmine, hheld, hL₁, hmk₁, hhfT, hmt, hd₁, hl₁, ht₁, hr₁I, hdc, hlc, hk, hkI⟩ :=
    OverCall.nestRunIdle (Ψ := Ψ) (A := A) s h ho hd hQ₀ hM hl ht hidle hargs hQf hex hws hdrop
  have hr₁ := hr₁I.ofIdle
  have hD : ∀ {c p : Nat → Nat} {t : RunState},
      GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k))))
        (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))) c p
        (s₁.callee (argRefs (fixed ++ args.take k))) t →
      (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q₀ t.g f) → rf = false → hdr.rc ≠ 1 →
        (∀ c, DropExhausts t.g.V.heap f c → ∀ oc, t.g.V.heap c = some oc →
            AllocBacked t.g.V c oc ∧ (c ≠ f → Packable c) ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs) ∧
          ∀ x ox, Q₀ x → t.g.V.heap x = some ox → 0 < ox.1.rc → ¬ DropTouches t.g.V.heap f x := by
    intro c p t hcal hdom h0 h1
    obtain ⟨hfr, hch⟩ := hdom h0 h1
    let a := argRefs (fixed ++ args.take k)
    -- `f` at the code's entry: the fixed arguments incremented, the body kept
    have hinc : IncEach (ObjBody.closure fn ar fixed).refs s.g.V s.g.rd V₀ rd₀ := by
      simpa [OverCall, h0, h1] using h
    have ho₁ : ∃ h₁ : ObjHdr, s₁.g.V.heap f = some (h₁, .closure fn ar fixed) := by
      rw [hV, hinc.1]; simp [ho]
    -- the callee's frame holds the reference the caller kept to `f`
    have hframe : 1 ≤ s₁.calleeHf hf a f := by
      have e : (if rf = true ∨ hdr.rc = 1 then single f f else 0) = 0 := by simp [h0, h1]
      have := hargs f; have := argRefs_take_le args k f
      simp only [RunState.calleeHf, a, hmine, e]; rw [argRefs_append]
      simp only [single_self] at *; omega
    obtain ⟨h₁, ho₁⟩ := ho₁
    have hMc : ∀ x, Q x → ¬ Q₀ x → 0 < s₁.calleeHf hf a x := fun x hq hq₀ => by
      have := hM x hq hq₀; simp only [RunState.calleeHf]; omega
    obtain ⟨of, hof, eof⟩ := GRun.frameBody hcal hdc hQ₀ hMc hframe ho₁ fun _ h => h
    simp only at eof
    -- counts at most 0 at entry stay so, on what the own steps protect
    have hR₁ := (hr₁.callMut hd hQ₀ hM).2.2.2.2.1
    have hR₂ := (hcal.callMut hdc hQ₀ hMc).2.2.2.2.1
    have hback : ∀ x ox, Q₀ x → t.g.V.heap x = some ox → 0 < ox.1.rc →
        ∃ o, s.g.V.heap x = some o ∧ 0 < o.1.rc := fun x ox hq hx hpos => by
      obtain ⟨o₁, ho₁', hp₁⟩ := hR₂.pos_back hq hx hpos
      exact hR₁.pos_back hq ho₁' hp₁
    refine ⟨fun c hc oc hoc => ?_, fun x ox hq hx hpos => ?_⟩
    · obtain ⟨hb, hpk⟩ := hfr c hc oc hoc
      refine ⟨hb, fun hcf => (hpk hcf).1, fun size fs => ?_⟩
      by_cases e : c = f
      · subst e; rw [hof] at hoc; cases hoc; rw [eof]; intro h; cases h
      · exact (hpk e).2 size fs
    · obtain ⟨o, hox, hpos₀⟩ := hback x ox hq hx hpos
      rintro (e | ⟨b, ob, hb, hob, hm⟩)
      · subst e; rw [ho] at hox; cases hox; have := hQf' h0 h1 hq; simp only at hpos₀; omega
      · by_cases e : b = f
        · subst e; rw [hof] at hob; cases hob; rw [eof] at hm
          have := hws h1 x hm hq o hox; omega
        · have := hch b ob e hb hob x hm ox hq hx; omega
  exact ⟨s₁, hOE, hV, hrd, hmine, hheld, hL₁, hmk₁, hhfT, hmt, hd₁, hl₁, ht₁, hr₁I, hdc, hlc,
    fun {c p t V₃ rd₃} hcal hti hret hdom => hk hcal hti hret (hD hcal hdom),
    fun {c p t V₃ rd₃} hcal hti hret hdom => hkI hcal hti hret (hD hcal.ofIdle hdom)⟩

/-- `OverCall.composeRunIdle` without the idle states. -/
theorem OverCall.composeRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) {rf : Bool} {f : Nat}
    {hdr : ObjHdr} {fn ar : Nat} {fixed args : List Nat} {k n : Nat} {V₀ : AllocView}
    {rd₀ : ByteReader}
    (h : OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hQf : hdr.rc = 1 → ¬ Q₀ f)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧
      (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hws : hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hdrop : rf = true → hdr.rc ≠ 1 → (Q₀ f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hQf' : rf = false → hdr.rc ≠ 1 → Q₀ f → hdr.rc ≤ 0) :
    ∃ s₁ : RunState, OverEntry s rf f hdr fixed n V₀ rd₀ s₁ ∧ s₁.g.V = V₀ ∧ s₁.g.rd = rd₀ ∧
      s₁.mine = (fun q => s.mine q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      s₁.g.held = (fun q => s.g.held q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      (rf = false → ∃ K, s₁.g.L = s.g.L ++ K ∧ UntrackedSkips V₀.heap K) ∧
      s₁.g.marks = s.g.marks ∧
      s₁.hfTok = s.hfTok ∧ (rf = false → hdr.rc = 1 → s₁.mineTok (f, n)) ∧
      Discipline Q hf s₁ ∧ s₁.Laid A hf ∧ s₁.g.TokensOK ∧
      GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf)
        (fun q => if rf = true ∨ hdr.rc = 1 then single f q else 0) (argRefs fixed) s s₁ ∧
      Discipline Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))
        (s₁.callee (argRefs (fixed ++ args.take k))) ∧
      (s₁.callee (argRefs (fixed ++ args.take k))).Laid A
        (s₁.calleeHf hf (argRefs (fixed ++ args.take k))) ∧
      ∀ {c p : Nat → Nat} {t : RunState} {V₃ : AllocView} {rd₃ : ByteReader},
        GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k))))
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))) c p
          (s₁.callee (argRefs (fixed ++ args.take k))) t → t.g.CallIdle →
        OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ →
        (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q₀ t.g f) →
        ∃ σ₃ : RunState, OverExit rf f hdr n (s₁.resume (argRefs (fixed ++ args.take k)) t) V₃ rd₃ σ₃ ∧
          σ₃.g.V = V₃ ∧ σ₃.g.rd = rd₃ ∧ σ₃.hfTok = s.hfTok ∧ σ₃.g.CallIdle ∧
          σ₃.mine = (fun q => (s₁.resume (argRefs (fixed ++ args.take k)) t).mine q -
            (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0)) ∧
          GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
              ∀ q, s.mine q - single f q - argRefs (args.take k) q ≤ u₁.mine q)
            (OtherStep A Ψ Q hf)
            (fun q => (if rf = true ∨ hdr.rc = 1 then single f q else 0) + c q +
              (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0))
            (fun q => argRefs fixed q + p q) s σ₃ :=
  let ⟨s₁, hOE, hV, hrd, hmine, hheld, hL₁, hmk₁, hhfT, hmt, hd₁, hl₁, ht₁, hr, hdc, hlc, hk, _⟩ :=
    OverCall.composeRunIdle (Ψ := Ψ) (A := A) (k := k) s h ho hd hQ₀ hM hl ht hidle hargs hQf hex hws hdrop hQf'
  ⟨s₁, hOE, hV, hrd, hmine, hheld, hL₁, hmk₁, hhfT, hmt, hd₁, hl₁, ht₁, hr.ofIdle, hdc, hlc, hk⟩

/-! ## Another thread's release -/

/-- **Another thread releases a reference it holds** to a
multi-threaded object (`lean_dec_ref` of a count that does not reach
zero, `DecRefLive`), as an `OtherStep`, from
a laid-out state of the discipline with well-formed tokens: the object's
count word is readable (it is visible, `hvis`) and apart from every
token's block; it changes the object's count alone, which the other
threads reach through a reference they use (`OtherAccessible`), and
stores nothing; it consumes none of the call's, the caller's or a
marking's parked references, nor any whose increment is pending or an
operation in flight parks (`ha`); no marking reserves
the object (`hres`), and, seen through a shared count alone, no marking
has marked it (`hvis`). `hneg` also admits a
count stuck past the single-threaded range (at most `Layout.rcStuckSt`,
which `rcKind` classes as overflowed single-threaded), visible through
the call's or the frame's reference: `decRef` leaves such a count as it
is, so the step changes only the held count and the ledger. -/
theorem OtherStep.releaseLive {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) (ht : s.g.TokensOK) {a : Nat} {o : Obj}
    {rc' : Int} {V' : AllocView} {rd' : ByteReader}
    (ha : s.mine a + hf a + s.g.markHeld a + s.g.pendHeld a + s.g.L.count (.incPending a) <
      s.g.held a) (hres : ¬ s.g.Reserved a)
    (ho : s.g.V.heap a = some o) (hneg : o.1.rc < 0) (hdec : decRef o.1.rc = some rc')
    (hvis : 0 < s.mine a + hf a ∨ isUnshared o.1.rc = false ∧ ¬ s.g.Marked a)
    (hrel : DecRefLive a s.g.V s.g.rd (.ok (V', rd'))) :
    OtherStep A Ψ Q hf (single a) (fun _ => 0) s
      ⟨⟨V', rd', fun q => s.g.held q + 0 - single a q,
        s.g.L ++ (if (rawCount o.1.rc).isSome ∧ rc' = o.1.rc then [.skippedDrop a] else []),
        s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, s.mine, s.mineTok, s.hfTok, s.callWin⟩ := by
  have ha1 : 1 ≤ s.g.held a := by omega
  obtain ⟨haD, -⟩ := hd.inv.1.held_live ha1
  have hv : Visible hf s a := .root (by
    rcases hvis with h | h
    · exact .inl h
    · exact .inr ⟨⟨o, ho, h.1, .inr h.2⟩, haD⟩)
  have hcw : CountWordAt A s.g.V s.g.rd a :=
    AllocView.LaidOff.countWordAt hl ho fun h => h.elim haD fun hn => hn hv
  have hca := AllocView.LaidOff.countApart hl ho
  obtain ⟨o₁, rc₁, ho₁, hdec₁, hG⟩ := hd.inv.decRefLive ha1 hrel
  rw [ho] at ho₁; cases ho₁
  rw [hdec] at hdec₁; cases hdec₁
  have hprim := Prim.decRefLive (A := A) (s := s.g) ha1 ho hdec hcw hrel
  obtain ⟨o₂, rc₂, ho₂, hdec₂, o₃, ho₃, hV', hw, hB⟩ := hrel
  rw [ho] at ho₂ ho₃; cases ho₂; cases ho₃
  rw [hdec] at hdec₂; cases hdec₂
  have hheap : ∀ x, x ≠ a → V'.heap x = s.g.V.heap x := fun x hx => by
    rw [hV']; simp [LeanHeap.setRc, hx]
  -- what the drop changes is `a`'s: its count word
  have hcha : ∀ {g' : GState} {x : Nat}, g'.V = V' → g'.rd = rd' → s.g.Changed g' x → x = a :=
    fun hV hrd hx => GState.Changed.eq_of_writes (n := 4) hl.1 ho
      (by have := (hl.1.2.1 a o ho).2; omega) (by rw [hrd]; exact hw)
      (fun y e => by rw [hV]; exact hheap y e) hx
  have hroot : OtherAccessible hf s a := .root (.inl (by simp only [GState.parkedHeld]; omega))
  refine ⟨.prim ⟨hprim, rfl, rfl, by simpa [GState.Inv] using hG, rfl, rfl, rfl, rfl, rfl⟩,
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x ox hx hpos hne => ?_, fun x ox o' y hx hx' hlt _ _ => ?_, rfl, rfl, fun b hb => ?_,
    OtherStep.staleRule_of fun y z _ _ => ?_, fun x hx hch => ?_, fun x hx hx' => absurd hx hx',
    fun w hwr _ => ?_, rfl, .inl rfl, fun op hop y hy oy hoy => ?_, fun _ _ => rfl⟩
  · have := hd.markHeld_le q
    simp only [GState.markHeld] at this ha ⊢
    by_cases e : q = a
    · subst e; simp only [single_self]; omega
    · simp only [single_ne e]; omega
  · have := hd.committed q
    simp only [GState.markHeld, GState.pendHeld] at this ha ⊢
    by_cases e : q = a
    · subst e; simp only [single_self]; omega
    · simp only [single_ne e, Nat.zero_add]; omega
  · rcases hx with hx | hx
    · obtain rfl := hcha rfl rfl hx; exact .inr (.inl hroot)
    · exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = a
    · subst e
      rw [ho] at hy
      rw [hV'] at hx; simp [LeanHeap.setRc, ho] at hx; subst hx
      simp at hy
    · rw [hheap x e] at hx; rw [hx] at hy; simp at hy
  · by_cases e : x = a
    · subst e; rw [ho] at hx; cases hx
      -- a negative unshared count is stuck: the drop leaves it, so the heap too
      have hst : o.1.rc ≤ Layout.rcStuckSt := by
        simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hpos; omega
      have hrc : rc' = o.1.rc := by
        have h1 : ¬ (1 < o.1.rc) := by omega
        have h2 : o.1.rc ≠ 0 := by omega
        have h3 : o.1.rc ≠ 1 := by omega
        have h4 : o.1.rc ≤ Layout.rcStickyDrop := by
          simp only [Layout.rcStuckSt, Layout.rcStickyDrop, Layout.intMin, Layout.rcIncMax] at hst ⊢
          omega
        simp only [decRef, decRefCold, h1, h2, h3, h4, ne_eq,
          not_false_eq_true, or_true] at hdec
        cases hdec; rfl
      obtain ⟨o₀, ho₀, -, -, hB₀, -, -⟩ := hcw
      rw [ho] at ho₀; cases ho₀
      have hrd : rd' = s.g.rd := ByteReader.eq_of_rewrite (by rw [rcBytes_length]; exact hw)
        hB₀ (by rw [hrc] at hB; exact hB)
      exact absurd hne (GState.not_changed (by rw [hV', hrc, LeanHeap.setRc_self ho]) hrd x)
    · exact absurd (hcha rfl rfl hne) e
  · rw [Prim.no_gain hprim hx hx' y] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · have hbb : b ∈ s.g.raw ++ s.g.resv := hd.tokens.2 b hb
    have hbp := ht.2.1 b hbb
    refine ⟨rfl, by rw [hV'], fun x h1 h2 => hw x ?_⟩
    rcases hca.2.1 b hbp with h | h <;> omega
  · simp only [List.count_append, Nat.add_eq_left]
    split <;> simp
  · have hxa : x ≠ a := fun e => hres (e ▸ hx)
    exfalso
    rcases hch with h | ⟨z, hz⟩ | ⟨h1, h2⟩
    · exact hxa (hcha rfl rfl h)
    · refine hz ?_
      simp only [List.count_append]
      split <;> simp
    · exact h2 h1
  · -- a writer's destination is hidden, so not the released object, which the call sees
    have hwf := hd.pendingEdge.wf w hwr
    have hra : w.dst ≠ a := fun e => hd.pendingEdge.hidden w hwr (e ▸ hv)
    refine ⟨by simp [single_ne hra], hwf.notD, hwf.notReserved, fun z => ?_⟩
    simp only [List.count_append]
    split <;> simp
  · -- a lender's object keeps its body and its `stale` entries; only `a`'s count moves
    refine ⟨?_, fun h => PendingOp.OK.keptAt_notD (hd.pendWF.lender op hop) hy h, fun z => ?_⟩
    · by_cases e : y = a
      · subst e; rw [ho] at hoy; cases hoy
        exact ⟨({ o.1 with rc := rc' }, o.2), by rw [hV']; simp [LeanHeap.setRc, ho], rfl,
          fun h => by omega, fun _ h => by
            simp only at h; subst h
            simp only [decRef, decRefCold] at hdec
            split at hdec <;> (try split at hdec) <;> (try split at hdec) <;> (try split at hdec) <;>
              simp_all <;> omega⟩
      · exact ⟨oy, by rw [hheap y e]; exact hoy, rfl, id, fun _ => id⟩
    · simp only [List.count_append]
      split <;> simp

/-! ## The scalar arm's drops -/

/-- The domain of a drop of `a` at the global state `g` that neither the
discipline nor the layout gives (`Discipline.dropPreGlobal`'s premises,
and its touching no single-threaded protected object, which `OwnStep`
asks): what it can exhaust allocator-backed, packable unless it is `a`,
and not a task; no single-threaded protected object touched. (Its ledger
half, no entry about what it can exhaust without a source, is the
discipline's, `Discipline.src_of_exhausts`.) -/
def DropDom (Q : Nat → Prop) (g : GState) (a : Nat) : Prop :=
  (∀ c, DropExhausts g.V.heap a c → ∀ oc, g.V.heap c = some oc →
    AllocBacked g.V c oc ∧ (c ≠ a → Packable c) ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs) ∧
  ∀ x ox, Q x → g.V.heap x = some ox → 0 < ox.1.rc → ¬ DropTouches g.V.heap a x

/-- The domains of `lean_dec` of each word of `ws` in turn, from the
state `σ`: a scalar's is nothing; an object's drop's is `DropDom` at the
state it runs in, and the rest's at the state that drop leaves (its
ledger the entry's and the drop's skips, `DropSkips`). -/
def DecEachDom (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) : RunState → List Nat → Prop
  | _, [] => True
  | σ, w :: ws => if IsScalar w then DecEachDom A Q hf σ ws
    else DropDom Q σ.g w ∧
      ∀ V₁ rd₁ L₂, DecRef w σ.g.V σ.g.rd (.ok (V₁, rd₁)) → DropSkips σ.g.V.heap V₁.heap w L₂ →
        DecEachDom A Q hf ⟨⟨V₁, rd₁, fun q => σ.g.held q - single w q, σ.g.L ++ L₂, σ.g.D, σ.g.dels,
          σ.g.raw,
          σ.g.resv, σ.g.marks, σ.g.pend⟩, fun q => σ.mine q - single w q, σ.mineTok, σ.hfTok, σ.callWin⟩ ws

/-- **`DecEach` as the call's own steps**, from a laid-out state of the
discipline in which the call holds the words' references, each drop's
domain derived but for `DecEachDom` (`Discipline.dropPreGlobal`). Its own steps are an idle call's, to idle states. -/
theorem DecEach.ownRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} :
    ∀ {ws : List Nat} (σ : RunState) {V' : AllocView} {rd' : ByteReader},
      DecEach ws σ.g.V σ.g.rd V' rd' → DecEachDom A Q hf σ ws → Discipline Q hf σ → σ.Laid A hf →
      σ.g.CallIdle → (∀ q, argRefs ws q ≤ σ.mine q) →
      ∃ (c : Nat → Nat) (u : RunState), GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧
          u.g.CallIdle ∧ u'.g.CallIdle) env c (fun _ => 0) σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q + argRefs ws q = σ.mine q) ∧
        u.mineTok = σ.mineTok ∧ u.hfTok = σ.hfTok ∧ u.g.CallIdle ∧
        (∀ q, u.g.held q + argRefs ws q = σ.g.held q) ∧
        (∃ K, DecEachSkips ws σ.g.V σ.g.rd V' rd' K ∧ u.g.L = σ.g.L ++ K) ∧
        u.g.D = σ.g.D ∧ u.g.dels = σ.g.dels ∧ u.g.raw = σ.g.raw ∧ u.g.resv = σ.g.resv ∧
        u.g.marks = σ.g.marks ∧ u.g.pend = σ.g.pend
  | [], σ, V', rd', h, _, _, _, hidle, _ => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, σ, .done σ, rfl, rfl, fun q => by simp [argRefs], rfl, rfl, hidle,
      fun q => by simp [argRefs], ⟨[], .nil _ _, (List.append_nil _).symm⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | w :: ws, σ, V', rd', h, hdom, hd, hl, hidle, hw => by
    by_cases hs : IsScalar w
    · simp only [DecEach, hs, ↓reduceIte] at h
      simp only [DecEachDom, hs, ↓reduceIte] at hdom
      obtain ⟨c, u, hr, hV, hrd, hm, ht, hh, hui, hhe, hfr⟩ :=
        DecEach.ownRunIdle σ h hdom hd hl hidle fun q => by rw [← argRefs_cons_scalar hs]; exact hw q
      obtain ⟨⟨K, hKs, hK⟩, hfr⟩ := hfr
      exact ⟨c, u, hr, hV, hrd, fun q => by rw [argRefs_cons_scalar hs]; exact hm q, ht, hh, hui,
        fun q => by rw [argRefs_cons_scalar hs]; exact hhe q,
        ⟨K, .scalar hs hKs, hK⟩, hfr⟩
    · simp only [DecEach, hs, ↓reduceIte] at h
      simp only [DecEachDom, hs, ↓reduceIte] at hdom
      obtain ⟨V₁, rd₁, hdec, hrest⟩ := h
      obtain ⟨⟨hfr, hch⟩, hnext⟩ := hdom
      have hw1 : 1 ≤ σ.mine w := by have := hw w; rw [argRefs_cons_obj hs] at this; simp at this; omega
      obtain ⟨L₂, hS, hr₁⟩ := OwnStep.decRefRun_skipsIdle (Q := Q) (hf := hf) σ
        (hd.dropPreGlobal hl hw1 hfr) hdec hw1
        (fun x ox hq hx hpos => DecRef.heap_eq_of_not_touches hdec (hch x ox hq hx hpos)) hidle
      have hd₁ := ((hr₁ (Qm := Q) (env := OtherStep A Ψ Q hf)).ofIdle.call hd).1
      have hl₁ := (hr₁ (Qm := Q) (env := OtherStep A Ψ Q hf)).ofIdle.laid hd hl
      obtain ⟨c, u, hr, hV, hrd, hm, ht, hh, hui, hhe, ⟨K, hKs, hK⟩, hD, hdl, hra, hrv, hmk, hpd⟩ :=
        DecEach.ownRunIdle (env := env) _ hrest (hnext _ _ _ hdec hS) hd₁ hl₁
        hidle fun q => by
          have := hw q; rw [argRefs_cons_obj hs] at this
          show argRefs ws q ≤ σ.mine q - single w q; omega
      refine ⟨_, u, (hr₁.append hr).cast (fun _ => rfl) (fun _ => rfl), hV, hrd, fun q => ?_, ht, hh, hui,
        fun q => ?_, ⟨L₂ ++ K, .drop hs hdec hS hKs, by rw [hK, List.append_assoc]⟩, hD, hdl, hra, hrv, hmk, hpd⟩
      · have := hm q; have := hw q
        rw [argRefs_cons_obj hs] at this ⊢
        simp only at *; omega
      · have h1 := hhe q; have h2 := hw q; have h3 := hd.held_ge q
        rw [argRefs_cons_obj hs] at h2 ⊢
        simp only at *; omega

/-- `DecEach.ownRunIdle` without the idle states. -/
theorem DecEach.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} :
    ∀ {ws : List Nat} (σ : RunState) {V' : AllocView} {rd' : ByteReader},
      DecEach ws σ.g.V σ.g.rd V' rd' → DecEachDom A Q hf σ ws → Discipline Q hf σ → σ.Laid A hf →
      σ.g.CallIdle → (∀ q, argRefs ws q ≤ σ.mine q) →
      ∃ (c : Nat → Nat) (u : RunState), GRun (OwnStepM A Ψ Q (fun _ => True) hf) env c (fun _ => 0) σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q + argRefs ws q = σ.mine q) ∧
        u.mineTok = σ.mineTok ∧ u.hfTok = σ.hfTok ∧ u.g.CallIdle ∧
        (∀ q, u.g.held q + argRefs ws q = σ.g.held q) ∧
        (∃ K, DecEachSkips ws σ.g.V σ.g.rd V' rd' K ∧ u.g.L = σ.g.L ++ K) ∧
        u.g.D = σ.g.D ∧ u.g.dels = σ.g.dels ∧ u.g.raw = σ.g.raw ∧ u.g.resv = σ.g.resv ∧
        u.g.marks = σ.g.marks ∧ u.g.pend = σ.g.pend :=
  fun σ _ _ h hdom hd hl hidle hw =>
    let ⟨c, u, hr, hrest⟩ := DecEach.ownRunIdle (Ψ := Ψ) (env := env) σ h hdom hd hl hidle hw
    ⟨c, u, hr.ofIdle, hrest⟩

/-! ## `lean_apply_n` as one caller run -/

/-- **A code's run tied to its contract, from one entry**: from the
callee state `κ` (frame `hf`) at which the code of `spec` is called with
the arguments `xs` at the view `V` and bytes `rd`, in the discipline,
laid out, with well-formed tokens, holding the arguments' references
and no storage token, for each successful execution of the code among
other threads (`spec.ExecI`, observed as `io`, returning `g` at `V₂` and
`rd₂`; each sequential one is among them as itself for a code legal
there, `CodeSpec.LegalI`, its observation sequential, its exchanges
admitted, `ICallObs.SeqX`: its operations, its own marks and its own
exchanges of a reference): along the other threads' steps
its events take from `κ` (`IEnvSteps`: none for one of operations
alone, `IEnvSteps.own`; a sequential one with marks still needs a mark
segment for each `.mark`, which `ILiftsAt.codeRunSeq` constructs, solo,
under its lift premises), it has a lifted run (`ILiftTrace`: the callee's own
steps alone for each operation, the other threads' step for each of
their events, a mark segment, the callee's own steps among other
threads', for each `mark`, so no other threads' step the execution does
not name), and every lifted run of it ends at a state `t` at that view
and bytes, holding the reference to `g` and no storage token, at which
`P g t` holds. Each lifted run is a run of the callee's frame from `κ`
(`ILiftTrace.grun`, `CodeRunsAt.run`). The application (`ApplyAux`)
selects the sequential executions. An interleaved application is to be
stated over pairs of an execution and a lifted run of it, reading the
run's end here, with this statement as it is; it covers the
interleavings a lifted run represents: every other threads' step during
the code observed as an event (one leaving the view and bytes as they
were too) that `ExecI` lists, each a step of theirs at the callee's
frame, outside a `mark` event's walk, whose interleaved steps the event
covers, and each of the code's other operations atomic (a ref exchange,
`refSwap`, one own step).

It is stated of one entry, any of the discipline's, and derived from
the code's contract (`ILiftsAt.codeRunsAt`): the code's run among other
threads' changes lifted to the callee's own steps and the other
threads' from `κ` (`ILifts.trace`, `ILifts.fin`). At a write permission `Pw` (SC-2): the states `DisciplineP Q Pw`, the other threads' steps and lifts at `Pw`, a callee's at its caller's; `CodeRunsAt` is the instance at `Pw = ⊥`. -/
def CodeRunsAtP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat) (κ : RunState)
    (spec : CodeSpec) (xs : List Nat) (V : AllocView) (rd : ByteReader)
    (P : Nat → RunState → Prop) : Prop :=
  DisciplineP Q Pw hf κ → κ.Laid A hf → κ.g.TokensOK → κ.g.CallIdle → κ.g.V = V → κ.g.rd = rd →
    κ.mine = argRefs xs → (∀ b, ¬ κ.mineTok b) → spec.Pre xs V rd →
    ∀ io g V₂ rd₂, spec.ExecI xs V rd io (.ok (g, V₂, rd₂)) →
      (IEnvStepsP A Ψ Q₀ Q Pw hf κ (CallState.entry xs V rd) io.events →
        ∃ t, ILiftTraceP A Ψ Q₀ Q Pw hf κ (CallState.entry xs V rd) io.events t) ∧
      ∀ t, ILiftTraceP A Ψ Q₀ Q Pw hf κ (CallState.entry xs V rd) io.events t →
        t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
        t.g.CallIdle ∧ P g t

/-- `CodeRunsAtP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev CodeRunsAt (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (κ : RunState)
    (spec : CodeSpec) (xs : List Nat) (V : AllocView) (rd : ByteReader)
    (P : Nat → RunState → Prop) : Prop :=
  CodeRunsAtP A Ψ Q₀ Q (fun _ => False) hf κ spec xs V rd P

/-- **The code's run from `CodeRunsAt`**, along the other threads' steps
the execution takes: a run of the callee's frame from `κ` to the end of
a lifted run, with what `CodeRunsAt` gives there. The run is of some
lifted run of the execution's events, not necessarily one through the
other threads' steps `hE` names: two steps of theirs may leave the same
view and bytes, and `CodeRunsAtP` gives a lifted run from `hE`, not that
one; what it gives at the end holds of every lifted run, so of this one.
At a general run index `Pw`; `CodeRunsAt.run` is its instance at `Pw = ⊥`. -/
theorem CodeRunsAtP.run {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {spec : CodeSpec}
    {xs : List Nat} {V : AllocView} {rd : ByteReader} {P : Nat → RunState → Prop}
    (h : CodeRunsAtP A Ψ Q₀ Q Pw hf κ spec xs V rd P) (hd : DisciplineP Q Pw hf κ) (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂)))
    (hE : IEnvStepsP A Ψ Q₀ Q Pw hf κ (CallState.entry xs V rd) io.events) :
    ∃ c p t, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t := by
  obtain ⟨hex1, hall⟩ := h hd hl ht hidle hV hrd hm hmt hpre io g V₂ rd₂ hex
  obtain ⟨t, htr⟩ := hex1 hE
  obtain ⟨c, p, hr⟩ := ILiftTraceP.grun htr
  exact ⟨c, p, t, hr, hall t htr⟩

/-- **The code's run from `CodeRunsAt`**, along the other threads' steps
the execution takes: a run of the callee's frame from `κ` to the end of
a lifted run, with what `CodeRunsAt` gives there. -/
theorem CodeRunsAt.run {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {spec : CodeSpec}
    {xs : List Nat} {V : AllocView} {rd : ByteReader} {P : Nat → RunState → Prop}
    (h : CodeRunsAt A Ψ Q₀ Q hf κ spec xs V rd P) (hd : Discipline Q hf κ) (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂)))
    (hE : IEnvSteps A Ψ Q₀ Q hf κ (CallState.entry xs V rd) io.events) :
    ∃ c p t, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t :=
  CodeRunsAtP.run h hd hl ht hidle hV hrd hm hmt hpre io g V₂ rd₂ hex hE

/-- **The code's run from `CodeRunsAtP`, framed at the run index `P`**
(SC-2P (3)): along the other threads' steps the execution takes, the run
of the callee's frame from `κ` that `CodeRunsAtP.run` gives, to the end
of a lifted run with what `CodeRunsAtP` gives there, on which, given two
premises `CodeRunsAtP.run` does not ask (`Q₀ ⊆ Q`, `hQ₀`, and a
reference in the callee's frame `hf` to each object of `Q \ Q₀`, `hM`),
(`GRun.callMutP_lent`) the discipline at `P` holds at the end, the
objects of `Q₀` outside `P` are related by a `Rely` step, each object of
`Q \ Q₀` by a `LentRun`, in `P` or not (an object-level relation: the
other threads' writes of a shared lent object are `InPlaceStep`s of it,
`SharedWrite.inPlaceStep`, `SharedRun.lentRun`), and each object of
`Q₀ ∩ P` by a `SharedRun`, the other threads' writes of it admitted. As for `CodeRunsAtP.run`, the run
is of some lifted run of the execution's events, not necessarily one
through the steps `hE` names; the frame holds of it. There is no
`CodeRunsAt.runMut`: at `Pw = ⊥` its last clause is empty. -/
theorem CodeRunsAtP.runMut {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState}
    {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader} {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : CodeRunsAtP A Ψ Q₀ Q Pw hf κ spec xs V rd P) (hd : DisciplineP Q Pw hf κ) (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂)))
    (hE : IEnvStepsP A Ψ Q₀ Q Pw hf κ (CallState.entry xs V rd) io.events) :
    ∃ c p t, GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t ∧ DisciplineP Q Pw hf t ∧
      Rely (fun a => Q₀ a ∧ ¬ Pw a) hf κ.g.V.heap t.g.V.heap ∧
      (∀ a, Q a → ¬ Q₀ a → ∃ o o', κ.g.V.heap a = some o ∧ t.g.V.heap a = some o' ∧
        LentRun (hf a) o o') ∧
      (∀ a, Q₀ a → Pw a → ∃ o o', κ.g.V.heap a = some o ∧ t.g.V.heap a = some o' ∧
        SharedRun false (hf a) o o') := by
  obtain ⟨c, p, t, hr, hrest⟩ := CodeRunsAtP.run h hd hl ht hidle hV hrd hm hmt hpre io g V₂ rd₂ hex hE
  obtain ⟨h1, -, -, -, h5, h6, h8⟩ := hr.callMutP_lent hd hQ₀ hM
  exact ⟨c, p, t, hr, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
    hrest.2.2.2.2.2, h1, h5, h6, h8⟩

/-- **A code's contract and its domain at one entry**, from the callee
state `κ` (frame `hf`) at which the code of `spec` is called with the
arguments `xs` at the view `V` and bytes `rd`, in the discipline at `Q`
(the objects the other threads' steps and the discipline protect), laid
out, with well-formed tokens, no marking of its own in progress
(`GState.CallIdle`), holding the arguments' references and no storage
token (`CodeRunsAt`'s entry): where the code's precondition
holds, the code is legal there under the environment `E`
(`CodeSpec.Legal`), and each execution it returns from is observed as
operations alone (`CallObs.toI`: a code whose execution there marks or
exchanges a ref does not meet `CodeLiftsAt`, whose clauses read the
operations' states; its contract among other threads is `ILiftsAt`,
met directly, `CodeLiftsAtP.iff`), at which the entry
meets the lift's conditions (`LiftEntry`, asked only when the observed
run has an operation: the ledger premise, the storage of what the code
reads, its globals rooted, no object of `Q₀` (the objects the code's
own steps protect, `LiftEntry` at `Q₀`) read but a persistent one,
the counts in range), from which each operation's domain where it runs
follows (`LiftStepOK.of_entry`), and at each lifted return state
(`RunState.lift`, the ledger `κ`'s followed by skips the run records,
`TraceSkips`), `P` holds of the result. Every part is a condition on
the code's entry or its own legal run, not a witness: `P` is what the
application asks after the code. It gives the code's run
(`CodeLiftsAt.codeRunsAt`). At a write permission `Pw` (SC-2): the states `DisciplineP Q Pw`, the other threads' steps and lifts at `Pw`, a callee's at its caller's; `CodeLiftsAt` is the instance at `Pw = ⊥`. -/
def CodeLiftsAtP (A : AddrProfile) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat) (E : RuntimeEnv A)
    (κ : RunState) (spec : CodeSpec) (xs : List Nat) (V : AllocView) (rd : ByteReader)
    (P : Nat → RunState → Prop) : Prop :=
  DisciplineP Q Pw hf κ → κ.Laid A hf → κ.g.TokensOK → κ.g.CallIdle → κ.g.V = V → κ.g.rd = rd →
    κ.mine = argRefs xs → (∀ b, ¬ κ.mineTok b) → spec.Pre xs V rd → spec.Legal E xs V rd ∧
    ∀ io g V₂ rd₂, spec.Exec xs V rd io (.ok (g, V₂, rd₂)) → ∃ obs : CallObs, io = obs.toI ∧
      (obs.states ≠ [] → LiftEntry A Q₀ hf spec.globals κ xs) ∧
      ∀ K, TraceSkips (CallState.entry xs V rd) obs.states K →
        P g (κ.lift K ⟨V₂, rd₂, resultRefs g, [], []⟩)

/-- A sequential observation of operations alone is determined by its
events and end (`CallObs.toI` is injective). -/
theorem CallObs.toI_injective {obs obs' : CallObs} (h : obs.toI = obs'.toI) : obs = obs' := by
  obtain ⟨st, e⟩ := obs
  obtain ⟨st', e'⟩ := obs'
  simp only [CallObs.toI, ICallObs.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : st = st' := (List.map_inj_right (fun _ _ h => by cases h; rfl)).mp h1
  have h2' : e = e' := by
    cases e <;> cases e' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq, ICallEnd.ordinary.injEq] at h2 ⊢ <;> first | rfl | exact h2
  subst h1' h2'; rfl

/-- **`CodeLiftsAtP` is its pre-S2 meaning plus operations alone at the
entry** (S2, L1): each successful execution is observed as operations
alone (`CallObs.toI`, so a code whose execution marks or exchanges a ref
does not meet it there, rather than meeting it vacuously), and the
pre-S2 clauses, over the operations' observations `obs` (the old
`CodeSpec.Exec` over `CallObs`, embedded as `Exec · obs.toI`), as they
were. -/
theorem CodeLiftsAtP.iff {Q₀ Q Pw : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} :
    CodeLiftsAtP A Q₀ Q Pw hf E κ spec xs V rd P ↔
      (DisciplineP Q Pw hf κ → κ.Laid A hf → κ.g.TokensOK → κ.g.CallIdle → κ.g.V = V →
        κ.g.rd = rd → κ.mine = argRefs xs → (∀ b, ¬ κ.mineTok b) → spec.Pre xs V rd →
        spec.Legal E xs V rd ∧
        (∀ io g V₂ rd₂, spec.Exec xs V rd io (.ok (g, V₂, rd₂)) → ∃ obs : CallObs, io = obs.toI) ∧
        ∀ (obs : CallObs) g V₂ rd₂, spec.Exec xs V rd obs.toI (.ok (g, V₂, rd₂)) →
          (obs.states ≠ [] → LiftEntry A Q₀ hf spec.globals κ xs) ∧
          ∀ K, TraceSkips (CallState.entry xs V rd) obs.states K →
            P g (κ.lift K ⟨V₂, rd₂, resultRefs g, [], []⟩)) := by
  constructor
  · intro h hd hl ht hi hV hrd hm hmt hpre
    obtain ⟨hleg, hall⟩ := h hd hl ht hi hV hrd hm hmt hpre
    refine ⟨hleg, fun io g V₂ rd₂ hx => (hall io g V₂ rd₂ hx).imp fun _ h => h.1,
      fun obs g V₂ rd₂ hx => ?_⟩
    obtain ⟨obs', he, h⟩ := hall _ g V₂ rd₂ hx
    rw [CallObs.toI_injective he]; exact h
  · intro h hd hl ht hi hV hrd hm hmt hpre
    obtain ⟨hleg, hops, hall⟩ := h hd hl ht hi hV hrd hm hmt hpre
    refine ⟨hleg, fun io g V₂ rd₂ hx => ?_⟩
    obtain ⟨obs, rfl⟩ := hops io g V₂ rd₂ hx
    exact ⟨obs, rfl, hall obs g V₂ rd₂ hx⟩

/-- `CodeLiftsAtP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev CodeLiftsAt (A : AddrProfile) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (E : RuntimeEnv A)
    (κ : RunState) (spec : CodeSpec) (xs : List Nat) (V : AllocView) (rd : ByteReader)
    (P : Nat → RunState → Prop) : Prop :=
  CodeLiftsAtP A Q₀ Q (fun _ => False) hf E κ spec xs V rd P

/-- **A code's contract among other threads and its domain at one
entry**, from the callee state `κ` (frame `hf`) at which the code of
`spec` is called with the arguments `xs` at the view `V` and bytes `rd`,
at `CodeRunsAt`'s entry (in the discipline at `Q`, laid out, with
well-formed tokens, no marking of its own in progress, holding the
arguments' references and no storage token): where the code's
precondition holds, the code is legal among other threads there under
the environment `E` (`CodeSpec.LegalI`), and each execution among other
threads it returns from meets what the lift asks of its events from the
entry (`ILifts`: each operation in its domain where it runs, at `Q₀`,
the objects the code's own steps protect; after each other threads'
event, the rest after every step of theirs, `OtherStep` at `Q`, leaving
its view and bytes), with, at the end, no marking of the call's own in
progress and `P` of the result. An event fixes only the view and bytes,
so every other threads' step leaving them is asked, the actual one
among them (a marking start and a step changing nothing may leave the
same view and bytes), and an event no step of theirs from the entry
leaves asks nothing: the executions are keyed by the arguments, view
and bytes, and one whose other threads' event is a step of theirs at
one entry and not at another of the same view and bytes is met at both
(`rRetainRelease` of the tests). `P` is what the application asks after
the code. Only the successful executions are asked: an aborting one's
events, its other threads' ones among them, are not checked against the
rely here, because no theorem lifts an abort's run among other
threads (a failing mark segment's end is read, `MarkFailSegment.permitted`,
but no lift of an aborting execution reaches one); a later theorem about
aborts among other threads must add that check (an `ILifts` with a trivial end for the aborting executions). It
gives the code's run
(`ILiftsAt.codeRunsAt`); a code no other thread interferes with meets
it from its sequential contract (`CodeLiftsAt.iLiftsAt`). At a write permission `Pw` (SC-2): the states `DisciplineP Q Pw`, the other threads' steps and lifts at `Pw`, a callee's at its caller's; `ILiftsAt` is the instance at `Pw = ⊥`. -/
def ILiftsAtP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat) (E : RuntimeEnv A)
    (κ : RunState) (spec : CodeSpec) (xs : List Nat) (V : AllocView) (rd : ByteReader)
    (P : Nat → RunState → Prop) : Prop :=
  DisciplineP Q Pw hf κ → κ.Laid A hf → κ.g.TokensOK → κ.g.CallIdle → κ.g.V = V → κ.g.rd = rd →
    κ.mine = argRefs xs → (∀ b, ¬ κ.mineTok b) → spec.Pre xs V rd → spec.LegalI E xs V rd ∧
    ∀ io g V₂ rd₂, spec.ExecI xs V rd io (.ok (g, V₂, rd₂)) →
      ILiftsP A Ψ Q₀ Q Pw hf spec.globals (fun τ _ => τ.g.CallIdle ∧ P g τ) κ
        (CallState.entry xs V rd) io.events

/-- `ILiftsAtP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ILiftsAt (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (E : RuntimeEnv A)
    (κ : RunState) (spec : CodeSpec) (xs : List Nat) (V : AllocView) (rd : ByteReader)
    (P : Nat → RunState → Prop) : Prop :=
  ILiftsAtP A Ψ Q₀ Q (fun _ => False) hf E κ spec xs V rd P

/-- **The code's run, from its contract among other threads**: the run
among other threads' changes of each successful execution
(`ICallPost`), lifted to the callee's own steps and the other threads'
from the entry along the steps they take (`ILifts.trace`), and every
such lift (`ILifts.fin`), ends at the outcome's view and bytes,
holding the result's reference and no token (the return state's
`resultRefs`, no raw or reserved block). A lift exists where the
execution's events meet the full premise `IEnvStepsP`, recursive along
them from the states they lift to (an other threads' step for each `env`
event, a mark segment for each `mark` event, the rest after every skip
list of each `own` event and from each `refSwap` event's lifted
successor): a successful execution
may name an event no step of theirs realizes from
this entry, which `ILiftsAtP` then asks nothing of; what holds at the
end holds of every lift that exists.
At a general run index `Pw`; `ILiftsAt.codeRunsAt` is its instance at `Pw = ⊥`. -/
theorem ILiftsAtP.codeRunsAt {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : ILiftsAtP A Ψ Q₀ Q Pw hf E κ spec xs V rd P) : CodeRunsAtP A Ψ Q₀ Q Pw hf κ spec xs V rd P := by
  intro hd hl ht hidle hV hrd hm hmt hpre io g V₂ rd₂ hex
  obtain ⟨hleg, hrest⟩ := h hd hl ht hidle hV hrd hm hmt hpre
  obtain ⟨⟨-, -, u, hrun, huV, hurd, huh, hur, hus⟩, -⟩ := hleg.2 io _ hex
  have hI := hrest io g V₂ rd₂ hex
  subst hV hrd
  refine ⟨fun hE => ILiftsP.trace hQ₀ hM hrun hI hE (RunState.at_entry hm hmt) hd hl ht,
    fun τ htr => ?_⟩
  obtain ⟨hτ, hidle', hP⟩ := ILiftsP.fin hQ₀ hM hrun hI htr (RunState.at_entry hm hmt) hd hl ht
  refine ⟨hτ.view.trans huV, hτ.bytes.trans hurd, hτ.mine.trans huh, fun b hb => ?_, hidle', hP⟩
  have := (hτ.mineTok b).mp hb
  rw [hur, hus] at this; cases this

/-- **The code's run, from its contract among other threads**: the run
among other threads' changes of each successful execution
(`ICallPost`), lifted to the callee's own steps and the other threads'
from the entry along the steps they take (`ILifts.trace`), and every
such lift (`ILifts.fin`), ends at the outcome's view and bytes,
holding the result's reference and no token (the return state's
`resultRefs`, no raw or reserved block). -/
theorem ILiftsAt.codeRunsAt {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P) : CodeRunsAt A Ψ Q₀ Q hf κ spec xs V rd P :=
  ILiftsAtP.codeRunsAt hQ₀ hM h

/-- **The code's run, from its contract among other threads, at an
observation of its operations alone, its own steps an idle call's**
(`ILifts.traceIdle`, `ILifts.fin`): as `ILiftsAt.codeRunsAt` with
`CodeRunsAt.run` there, the run built so that each of its own steps is
from and to a state at which the call's own marking is idle, with no
other threads' step. The run is built so (`ILiftsP.traceIdle`), but the
conclusion states it with the other threads' steps `OtherStepP`, so it
does not by itself rule them out; it gives the idle states at the own
steps.
At a general run index `Pw`; `ILiftsAt.codeRunIdle` is its instance at `Pw = ⊥`. -/
theorem ILiftsAtP.codeRunIdle {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : ILiftsAtP A Ψ Q₀ Q Pw hf E κ spec xs V rd P) (hd : DisciplineP Q Pw hf κ) (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂))) {tr : List CallState}
    (hev : io.events = tr.map .own) :
    ∃ c p t, GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
        (OtherStepP A Ψ Q Pw hf) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t := by
  obtain ⟨hleg, hrest⟩ := h hd hl ht hidle hV hrd hm hmt hpre
  obtain ⟨⟨-, -, u, hrun, huV, hurd, huh, hur, hus⟩, -⟩ := hleg.2 io _ hex
  have hI := hrest io g V₂ rd₂ hex
  subst hV hrd
  rw [hev] at hrun hI
  obtain ⟨τ, htr, c, p, hτ⟩ :=
    ILiftsP.traceIdle hQ₀ hM hrun hI (RunState.at_entry hm hmt) hd hl ht
  obtain ⟨hτ', hidle', hP⟩ := ILiftsP.fin hQ₀ hM hrun hI htr (RunState.at_entry hm hmt) hd hl ht
  refine ⟨c, p, τ, hτ.mono (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.elim), hτ'.view.trans huV,
    hτ'.bytes.trans hurd, hτ'.mine.trans huh, fun b hb => ?_, hidle', hP⟩
  have := (hτ'.mineTok b).mp hb
  rw [hur, hus] at this; cases this

/-- **The code's run, from its contract among other threads, at an
observation of its operations alone, its own steps an idle call's**
(`ILifts.traceIdle`, `ILifts.fin`): as `ILiftsAt.codeRunsAt` with
`CodeRunsAt.run` there, the run built so that each of its own steps is
from and to a state at which the call's own marking is idle, with no
other threads' step. -/
theorem ILiftsAt.codeRunIdle {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P) (hd : Discipline Q hf κ) (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂))) {tr : List CallState}
    (hev : io.events = tr.map .own) :
    ∃ c p t, GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
        (OtherStep A Ψ Q hf) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t :=
  ILiftsAtP.codeRunIdle hQ₀ hM h hd hl ht hidle hV hrd hm hmt hpre io g V₂ rd₂ hex hev

/-- **The code's run, from its contract among other threads, at a
sequential observation, with no other threads' step** (S2,
`ILifts.traceSeq`, `ILifts.fin`): as `ILiftsAt.codeRunsAt` with
`CodeRunsAt.run` there, the run built from the observation alone: each
operation's own steps, and each mark the call's own walk alone
(`MarkSegment.soloRun`), its `MarkSet` outside `Q₀` by `ILifts`' mark
domain. A sequential execution is one among other threads observed as
itself and sequential (`CodeSpec.LegalI`'s first clause). -/
theorem ILiftsAt.codeRunSeq {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P) (hd : Discipline Q hf κ) (hl : κ.Laid A hf)
    (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hV : κ.g.V = V) (hrd : κ.g.rd = rd)
    (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b) (hpre : spec.Pre xs V rd)
    (io : ICallObs) (g : Nat) (V₂ : AllocView) (rd₂ : ByteReader)
    (hex : spec.ExecI xs V rd io (.ok (g, V₂, rd₂))) (hseq : io.SeqX (CallState.entry xs V rd)) :
    ∃ c p t, GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p κ t ∧
      t.g.V = V₂ ∧ t.g.rd = rd₂ ∧ t.mine = resultRefs g ∧ (∀ b, ¬ t.mineTok b) ∧
      t.g.CallIdle ∧ P g t := by
  obtain ⟨hleg, hrest⟩ := h hd hl ht hidle hV hrd hm hmt hpre
  obtain ⟨⟨-, -, u, hrun, huV, hurd, huh, hur, hus⟩, -⟩ := hleg.2 io _ hex
  have hI := hrest io g V₂ rd₂ hex
  subst hV hrd
  obtain ⟨τ, htr, c, p, hτ⟩ :=
    ILifts.traceSeq hQ₀ hM hrun hseq.1 hI (RunState.at_entry hm hmt) hd hl ht
  obtain ⟨hτ', hidle', hP⟩ := ILifts.fin hQ₀ hM hrun hI htr (RunState.at_entry hm hmt) hd hl ht
  refine ⟨c, p, τ, hτ, hτ'.view.trans huV, hτ'.bytes.trans hurd, hτ'.mine.trans huh,
    fun b hb => ?_, hidle', hP⟩
  have := (hτ'.mineTok b).mp hb
  rw [hur, hus] at this; cases this

/-- **A sequential contract is one among other threads**, for a code no
other thread interferes with (`CodeSpec.SeqI`): each execution among
other threads a sequential one with no other thread's event, legal
(`CodeSpec.Legal.legalI`), meeting what the lift asks from the entry's
conditions (`LegalRun.iLifts_entry`). -/
theorem CodeLiftsAt.iLiftsAt {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} (hS : spec.SeqI) (hQ₀ : ∀ x, Q₀ x → Q x)
    (h : CodeLiftsAt A Q₀ Q hf E κ spec xs V rd P) : ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P := by
  intro hd hl ht hidle hV hrd hm hmt hpre
  obtain ⟨hleg, hrest⟩ := h hd hl ht hidle hV hrd hm hmt hpre
  refine ⟨hleg.legalI hS, fun io g V₂ rd₂ hex => ?_⟩
  have hex' := (hS _ _ _ _ _).mp hex
  obtain ⟨obs, rfl, hent, hP⟩ := hrest io g V₂ rd₂ hex'
  obtain ⟨-, -, u, hrun, huV, hurd, huh, hur, hus⟩ := (hleg obs.toI _ hex').1.callPost
  subst hV hrd
  have hu : u = ⟨V₂, rd₂, resultRefs g, [], []⟩ := by
    obtain ⟨_, _, _, _, _⟩ := u; simp only at huV hurd huh hur hus; subst huV hurd huh hur hus; rfl
  subst hu
  exact LegalRun.iLifts_entry hQ₀ hrun hd hl ht hidle hm hmt hent fun K hK => ⟨hidle, hP K hK⟩

/-- **`CodeLiftsAt.iLiftsAt` at its strength before exchanges were
admitted** (S2): besides `ILiftsAt`, at its entry conditions each
sequential execution is observed with no exchange (`ICallObs.Seq`,
`CodeSpec.Legal`'s `SCallPost`). `ILiftsAt.seq_old` turns this into
`ILiftsAt` with `LegalI`'s first clause read with `Seq`, the form
`CodeLiftsAt.iLiftsAt` concluded before `LegalI` read `SeqX`. -/
theorem CodeLiftsAt.iLiftsAt_seq {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} (hS : spec.SeqI) (hQ₀ : ∀ x, Q₀ x → Q x)
    (h : CodeLiftsAt A Q₀ Q hf E κ spec xs V rd P) :
    ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P ∧
      (Discipline Q hf κ → κ.Laid A hf → κ.g.TokensOK → κ.g.CallIdle → κ.g.V = V → κ.g.rd = rd →
        κ.mine = argRefs xs → (∀ b, ¬ κ.mineTok b) → spec.Pre xs V rd →
        ∀ io out, spec.Exec xs V rd io out → io.Seq (CallState.entry xs V rd)) :=
  ⟨h.iLiftsAt hS hQ₀, fun hd hl ht hidle hV hrd hm hmt hpre io out hx =>
    ((h hd hl ht hidle hV hrd hm hmt hpre).1 io out hx).1.2⟩

/-- **`ILiftsAt` with exchange-free sequential executions is `ILiftsAt`
with `LegalI`'s first clause read with `Seq`**, as it read before
exchanges were admitted (S2; written out here, that form having no
name). -/
theorem ILiftsAt.seq_old {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop}
    (h : ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P ∧
      (Discipline Q hf κ → κ.Laid A hf → κ.g.TokensOK → κ.g.CallIdle → κ.g.V = V → κ.g.rd = rd →
        κ.mine = argRefs xs → (∀ b, ¬ κ.mineTok b) → spec.Pre xs V rd →
        ∀ io out, spec.Exec xs V rd io out → io.Seq (CallState.entry xs V rd))) :
    Discipline Q hf κ → κ.Laid A hf → κ.g.TokensOK → κ.g.CallIdle → κ.g.V = V → κ.g.rd = rd →
      κ.mine = argRefs xs → (∀ b, ¬ κ.mineTok b) → spec.Pre xs V rd →
      ((∀ io out, spec.Exec xs V rd io out →
          spec.ExecI xs V rd io out ∧ io.Seq (CallState.entry xs V rd)) ∧
        ∀ io out, spec.ExecI xs V rd io out →
          ICallPost E spec.globals spec.policy xs V rd io out ∧
            io.demand (CallState.entry xs V rd) ≤ spec.bound xs V.heap) ∧
      ∀ io g V₂ rd₂, spec.ExecI xs V rd io (.ok (g, V₂, rd₂)) →
        ILiftsP A Ψ Q₀ Q (fun _ => False) hf spec.globals (fun τ _ => τ.g.CallIdle ∧ P g τ) κ
          (CallState.entry xs V rd) io.events :=
  fun hd hl ht hidle hV hrd hm hmt hpre =>
    have h₁ := h.1 hd hl ht hidle hV hrd hm hmt hpre
    ⟨CodeSpec.LegalI.seq_old ⟨h₁.1, h.2 hd hl ht hidle hV hrd hm hmt hpre⟩, h₁.2⟩

/-- **The code's run, from its sequential contract**, for a code no
other thread interferes with (`CodeLiftsAt.iLiftsAt`,
`ILiftsAt.codeRunsAt`). -/
theorem CodeLiftsAt.codeRunsAt {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {κ : RunState} {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader}
    {P : Nat → RunState → Prop} (hS : spec.SeqI) (hQ₀ : ∀ x, Q₀ x → Q x)
    (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) (h : CodeLiftsAt A Q₀ Q hf E κ spec xs V rd P) :
    CodeRunsAt A Ψ Q₀ Q hf κ spec xs V rd P :=
  (h.iLiftsAt hS hQ₀).codeRunsAt hQ₀ hM

/-- The domain of a release of the closure `f` (header `hdr`, body
`closure fn ar fixed`) at the global state `g` that neither the
discipline nor the layout gives (`ReleaseClosure.ownRun`'s): an
exclusive one's entries all `stale`, its block recorded, not protected;
a shared one's fixed arguments and itself no single-threaded protected
objects, and, if the drop can exhaust it, its block recorded. -/
def ReleaseDom (Q : Nat → Prop) (g : GState) (f : Nat) (hdr : ObjHdr) (fn ar : Nat)
    (fixed : List Nat) : Prop :=
  (hdr.rc = 1 → StaleOnly g.L f ∧ AllocBacked g.V f (hdr, .closure fn ar fixed) ∧ ¬ Q f) ∧
  (hdr.rc ≠ 1 →
    (∀ w ∈ (ObjBody.closure fn ar fixed).refs, Q w → ∀ ow, g.V.heap w = some ow → ow.1.rc ≤ 0) ∧
    (Q f → hdr.rc ≤ 0) ∧
    (DropExhausts (g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
      AllocBacked g.V f (hdr, .closure fn ar fixed)))

/-- **A state at the end of an application** of `f` to `args` from `σ`,
returning `r` at `V'` and `rd'`, as the scalar arm's drops
(`DecEach.ownRun`) and `fix_args` (`FixArgs.ownRun`) leave it: of the
discipline, laid out, with well-formed tokens, the call's own marking
idle, at that view and bytes; the call and the threads together holding
what `σ` held less `f` and the arguments and plus the result (the
others' references `σ`'s); `σ`'s ledger followed by skips `Sk` admits
(`ApplyDom` passes the arm's: the drops' `DecEachSkips`, from `σ`'s view
and bytes to the outcome's; `fix_args`'s release's `ReleaseSkips`, on
the heap before the fresh closure, to the outcome's less it); `σ`'s
deletion list, deletions in progress, token lists, markings and
operations in flight; `σ`'s tokens of the call's (`fix_args`'s block
adopted) and of its caller's frame. `ApplyDom`'s scalar and `fix_args`
arms ask their continuation at every such state: the end their own
steps leave, named as `OverExit` names `OverReturn`'s. At a write permission `Pw` (SC-2): the states `DisciplineP Q Pw`, the other threads' steps and lifts at `Pw`, a callee's at its caller's; `ApplyEnd` is the instance at `Pw = ⊥`. -/
def ApplyEndP (A : AddrProfile) (Q Pw : Nat → Prop) (hf : Nat → Nat) (σ : RunState) (f : Nat)
    (args : List Nat) (r : Nat) (V' : AllocView) (rd' : ByteReader) (Sk : List InFlight → Prop)
    (u : RunState) : Prop :=
  DisciplineP Q Pw hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧ u.g.V = V' ∧ u.g.rd = rd' ∧
    (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
    (∀ q, u.g.held q + argRefs (f :: args) q = σ.g.held q + resultRefs r q) ∧
    (∃ K, Sk K ∧ u.g.L = σ.g.L ++ K) ∧ u.g.D = σ.g.D ∧ u.g.dels = σ.g.dels ∧ u.g.raw = σ.g.raw ∧
    u.g.resv = σ.g.resv ∧ u.g.marks = σ.g.marks ∧ u.g.pend = σ.g.pend ∧ u.mineTok = σ.mineTok

/-- `ApplyEndP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyEnd (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (σ : RunState) (f : Nat)
    (args : List Nat) (r : Nat) (V' : AllocView) (rd' : ByteReader) (Sk : List InFlight → Prop)
    (u : RunState) : Prop :=
  ApplyEndP A Q (fun _ => False) hf σ f args r V' rd' Sk u

/-- **The domain of `lean_apply_n(f, args)` from the caller state `σ`**,
as `ApplyAux` recurses (`fuel` rounds of over-application): what each
phase asks that neither the discipline nor the layout gives, at the
state the composition has it run in, and no other: the code's run at
the entry the release or `OverCall`'s own steps build (`ReleaseEntry`,
`OverEntry`), and what runs after the code at the lifted end of the
code's run (`ILiftsAt`'s `P`), then at the state `OverReturn`'s own step leaves
(`OverExit`), and the continuation `P r u` at the application's actual
end `u` returning `r` (what the caller does next, asked where it runs):
- a scalar `f`: the drops of the arguments (`DecEachDom`);
- `fix_args`: a packable result and the release's domain (`ReleaseDom`);
- a saturated call: the release's domain, and the code's contract among
  other threads at that entry (`ILiftsAt`; for a code no other thread
  interferes with, its sequential one, `CodeLiftsAt.iLiftsAt`);
- an over-application: `OverCall.composeRun`'s premises at entry, the
  code's run tied to its contract, ending where the drop of a shared
  `f` after the call has its domain (`ResumeDropOK`), and where the
  domain of the application of the result to the rest holds at the
  state `OverReturn` leaves. At a write permission `Pw` (SC-2): the states `DisciplineP Q Pw`, the other threads' steps and lifts at `Pw`, a callee's at its caller's; `ApplyDom` is the instance at `Pw = ⊥`. -/
def ApplyDomP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (P : Nat → RunState → Prop) : Nat → RunState → Nat → List Nat → Prop
  | 0, _, _, _ => True
  | fuel + 1, σ, f, args =>
    if IsScalar f then DecEachDom A Q₀ hf σ args ∧
      ∀ V' rd', DecEach args σ.g.V σ.g.rd V' rd' →
        ∀ u, ApplyEndP A Q Pw hf σ f args f V' rd' (DecEachSkips args σ.g.V σ.g.rd V' rd') u → P f u
    else ∀ hdr fn ar fixed, σ.g.V.heap f = some (hdr, .closure fn ar fixed) →
      match applyCase fixed.length ar args.length with
      | .under => (∀ r V' rd', FixArgs E f args σ.g.V σ.g.rd (.ok (r, V', rd')) → Packable r) ∧
          ReleaseDom Q₀ σ.g f hdr fn ar fixed ∧
          ∀ r V' rd', FixArgs E f args σ.g.V σ.g.rd (.ok (r, V', rd')) →
            ∀ u, ApplyEndP A Q Pw hf σ f args r V' rd' (ReleaseSkips σ.g.V.heap (V'.heap.erase r) f) u →
              P r u
      | .exact =>
        ReleaseDom Q₀ σ.g f hdr fn ar fixed ∧
        ∀ spec, S fn = some spec → ∀ V₁ rd₁, ReleaseClosure f σ.g.V σ.g.rd V₁ rd₁ →
          ∀ s₁, ReleaseEntry σ f fixed V₁ rd₁ s₁ →
          ILiftsAtP A ((Q, hf) :: Ψ) Q₀ Q Pw (s₁.calleeHf hf (argRefs (fixed ++ args))) E
            (s₁.callee (argRefs (fixed ++ args))) spec (fixed ++ args) V₁ rd₁ fun g t =>
              P g (s₁.resume (argRefs (fixed ++ args)) t)
      | .over rf =>
        (hdr.rc = 1 → ¬ Q₀ f) ∧
        (hdr.rc = 1 → StaleOnly σ.g.L f ∧
          (rf = true → AllocBacked σ.g.V f (hdr, .closure fn ar fixed))) ∧
        (hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
          Q₀ w → ∀ ow, σ.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧
        (rf = true → hdr.rc ≠ 1 → (Q₀ f → hdr.rc ≤ 0) ∧
          (DropExhausts (σ.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
            AllocBacked σ.g.V f (hdr, .closure fn ar fixed))) ∧
        (rf = false → hdr.rc ≠ 1 → Q₀ f → hdr.rc ≤ 0) ∧
        ∀ spec, S fn = some spec → ∀ n V₀ rd₀,
          OverCall rf f hdr fn ar fixed n σ.g.V σ.g.rd V₀ rd₀ →
          ∀ s₁, OverEntry σ rf f hdr fixed n V₀ rd₀ s₁ →
          ILiftsAtP A ((Q, hf) :: Ψ) Q₀ Q Pw (s₁.calleeHf hf (argRefs (fixed ++ args.take (ar - fixed.length)))) E
            (s₁.callee (argRefs (fixed ++ args.take (ar - fixed.length))))
            spec (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ fun g t =>
              (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q₀ t.g f) ∧
              ∀ V₃ rd₃, OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ →
                ∀ σ₃, OverExit rf f hdr n
                    (s₁.resume (argRefs (fixed ++ args.take (ar - fixed.length))) t) V₃ rd₃ σ₃ →
                  ApplyDomP A Ψ Q₀ Q Pw hf S E P fuel σ₃ g (args.drop (ar - fixed.length))

/-- `ApplyDomP` with no slot of an object of `Q` written by the other threads (`Pw = ⊥`). -/
abbrev ApplyDom (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (P : Nat → RunState → Prop) : Nat → RunState → Nat → List Nat → Prop :=
  ApplyDomP A Ψ Q₀ Q (fun _ => False) hf S E P

/-- A callee's frame holds what its caller's does. -/
theorem calleeHf_pos {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    {σ : RunState} {a : Nat → Nat} : ∀ x, Q x → ¬ Q₀ x → 0 < σ.calleeHf hf a x := fun x hq hn => by
  have := hM x hq hn; simp only [RunState.calleeHf]; omega

theorem argRefs_cons_result (g : Nat) (l : List Nat) (q : Nat) :
    argRefs (g :: l) q = argRefs l q + resultRefs g q := by
  rw [argRefs_cons]; simp only [resultRefs]
  by_cases e : q = g
  · subst e; rfl
  · simp [e]

theorem argRefs_take_drop (l : List Nat) (k q : Nat) :
    argRefs l q = argRefs (l.take k) q + argRefs (l.drop k) q := by
  rw [← argRefs_append, List.take_append_drop]

/-- **`lean_apply_n(f, args)` as one caller run.** A successful
application (`ApplyAux`, any number of rounds), from a laid-out state of
the discipline with well-formed tokens in which the call holds `f` and
the arguments, under the domains it asks (`ApplyDom`, which includes
each code's contract among other threads at its entry, `ILiftsAt`, from
which `ILiftsAt.codeRunsAt` gives its run for each sequential
execution, one among other threads as itself with no other threads'
step, `CodeSpec.LegalI`, `IEnvSteps.own`), is a run of the
caller's to a state at the application's view and bytes, holding what
it held less `f` and the arguments and plus the result, the call's own
marking idle, at which `ApplyDom`'s continuation `P` holds: the scalar
arm's drops (`DecEach.ownRun`); `fix_args` (`FixArgs.ownRun`); a
saturated call (`ReleaseClosure.nestRun`, then the code's run nested);
an over-application (`OverCall.composeRun`: `OverCall`'s run, the code's
nested, `OverReturn`'s), followed by the application of the code's
result to the rest, recursively. Its own steps are an idle call's, to idle states (`ApplyAux.nestRunIdle`): each phase's (`…Idle`) and each code's, lifted from its operations (`ILiftsAt.codeRunIdle`), so its call marks nothing. That needs each code observed as operations alone (`CodeSpecs.OpsOnly`, `hops`, a permanent premise of the idle-call witness: a code that marks takes its walk's busy steps); `ApplyAux.nestRun` is the run with marks. -/
theorem ApplyAux.nestRunIdle {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) (hops : CodeSpecs.OpsOnly S) :
    ∀ (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
      {rd' : ByteReader},
      ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')) →
      ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
      (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
      ∃ (c p : Nat → Nat) (u : RunState),
        GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧ u₁.g.CallIdle) ∧
            ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧
        (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
        u.g.CallIdle ∧ P r u
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | fuel + 1, σ, f, args, r, V', rd', h, hdom, hd, hl, ht, hidle, hw => by
    by_cases hfs : IsScalar f
    · simp only [ApplyAux, hfs, ↓reduceIte] at h
      simp only [ApplyDom, ApplyDomP, hfs, ↓reduceIte] at hdom
      obtain ⟨rfl, hdec⟩ := h
      obtain ⟨hdom, hPd⟩ := hdom
      obtain ⟨c, u, hr, hV, hrd, hm, hmt, hh, hui, hhe, hK, hD, hdl, hra, hrv, hmk, hpd⟩ :=
        DecEach.ownRunIdle (Ψ := Ψ) (Q := Q₀) (env := OtherStep A Ψ Q hf)
        σ hdec hdom (hd.mono hQ₀) hl hidle fun q => by rw [← argRefs_cons_scalar hfs]; exact hw q
      have hrQ := (hr.anyMIdle (Qm := Q)).ofIdle
      have hc := (hrQ.callMut hd hQ₀ hM).2.2.2.1
      have hmeq : ∀ q, u.mine q + argRefs (r :: args) q = σ.mine q + resultRefs r q := fun q => by
        rw [argRefs_cons_scalar hfs]; simp only [resultRefs, hfs, not_true_eq_false, and_false,
          ↓reduceIte]; have := hm q; omega
      refine ⟨c, _, u, (hr.anyMIdle.aboveMIdle fun q => ?_), hV, hrd, hmeq, hh, hui,
        hPd _ _ hdec u ⟨(hrQ.callMut hd hQ₀ hM).1, hrQ.laidMut hd hQ₀ hM hl, hrQ.tokensMut hd hQ₀ hM hl ht,
          hui, hV, hrd, hmeq, hh, fun q => ?_, hK, hD, hdl, hra, hrv, hmk, hpd, hmt⟩⟩
      · have := hc q; have := hm q; rw [argRefs_cons_scalar hfs]; omega
      · rw [argRefs_cons_scalar hfs]; simp only [resultRefs, hfs, not_true_eq_false, and_false,
          ↓reduceIte]; have := hhe q; omega
    simp only [ApplyAux, hfs, ↓reduceIte] at h
    simp only [ApplyDom, ApplyDomP, hfs, ↓reduceIte] at hdom
    obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
    have hD := hdom hdr fn ar fixed ho
    have hargs : ∀ q, argRefs args q + single f q ≤ σ.mine q := fun q => by
      rw [← argRefs_cons_obj hfs]; exact hw q
    revert h hD
    generalize applyCase fixed.length ar args.length = ac
    intro h hD
    cases ac with
    | under =>
      obtain ⟨hE, hrel, hPu⟩ := hD
      have hfa := h
      simp only [FixArgs] at hfa
      obtain ⟨_, _, _, _, _, hfb, _⟩ := hfa
      have hrs : ¬ IsScalar r := fun hs => by
        have := hfb.2.2.1.2.1; unfold IsScalar at hs; omega
      obtain ⟨_, _, _, _, _, K, mt, hKS, hmt, hrun⟩ := FixArgs.ownRunIdle (Ψ := Ψ) (Q := Q₀) (env := OtherStep A Ψ Q hf) σ h
        (hE r V' rd' h) (hd.mono hQ₀) hl ht hidle hargs fun hdr' fn' ar' fixed' ho' => by
          rw [ho] at ho'; cases ho'; exact hrel
      have hrun' : GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧
          u₁.g.CallIdle) ∧ ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) _ _ σ _ :=
        hrun.anyM_aboveIdle.above_mono (fun q => by rw [argRefs_cons_obj hfs]; omega)
      have hrQ := hrun'.of_above.ofIdle
      refine ⟨_, _, _, hrun', rfl, rfl, ?hm, rfl, hidle,
        hPu r V' rd' h _ ⟨(hrQ.callMut hd hQ₀ hM).1, hrQ.laidMut hd hQ₀ hM hl, hrQ.tokensMut hd hQ₀ hM hl ht,
          hidle, rfl, rfl, ?hm, rfl, fun q => ?_, ⟨K, hKS, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
          funext fun b => propext ⟨fun h => ((hmt b).1 h).1, fun h => (hmt b).2 ⟨h, hd.tokens.2 b (.inl h)⟩⟩⟩⟩
      · intro q
        have := hargs q
        rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
        by_cases e : q = r
        · subst e; simp only [single_self, ↓reduceIte]; omega
        · simp only [e, ↓reduceIte, single_ne e]; omega
      · have := hargs q; have := hd.held_ge q
        rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
        by_cases e : q = r
        · subst e; simp only [single_self, ↓reduceIte]; omega
        · simp only [e, ↓reduceIte, single_ne e]; omega
    | exact =>
      obtain ⟨spec, hS, V₁, rd₁, hrel, hpre, hpost⟩ := h
      obtain ⟨⟨hex, hsh⟩, hcode⟩ := hD
      obtain ⟨s₁, hRE, hV, hrd, hm, -, hhf, hidle₁, -, -, hr₁, hdc, hlc, hk₀, hk⟩ :=
        ReleaseClosure.nestRunIdle (Ψ := Ψ) (A := A) σ hrel ho hd hQ₀ hM hl hidle hargs hex hsh
      have ht₁ := hr₁.ofIdle.tokensMut hd hQ₀ hM hl ht
      have hc := hcode spec hS V₁ rd₁ hrel s₁ hRE
      obtain ⟨io, hio⟩ := hpost
      obtain ⟨obs, rfl⟩ := hops _ spec hS _ _ _ _ _ hio
      obtain ⟨c', p', t, hcal, htV, htrd, htm, -, hti, hPt⟩ :=
        ILiftsAt.codeRunIdle hQ₀ (calleeHf_pos hM) hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h) hpre
          obs.toI r V' rd' ((hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h) hpre).1.1 obs.toI _ hio).1
          rfl
      obtain ⟨-, hmres⟩ := hk₀ hcal.ofIdle
      have hrun := hk hcal
      refine ⟨_, _, _, hrun.above_mono (fun q => by rw [argRefs_cons_obj hfs]; omega), htV, htrd,
        fun q => ?_, hhf, hti, hPt⟩
      simp only [hmres, htm, argRefs_cons_obj hfs]; have := hargs q; omega
    | over rf =>
      obtain ⟨spec, hS, n, V₀, rd₀, hoc, hpre, hrest⟩ := h
      obtain ⟨hQf, hex, hws, hdrop, hQf', hnext⟩ := hD
      rcases hrest with ⟨-, e⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, hrec⟩
      · cases e
      obtain ⟨s₁, hOE, hV, hrd, hm, -, -, hmk₁, hhf, -, -, -, ht₁, -, hdc, hlc, -, hk⟩ :=
        OverCall.composeRunIdle (Ψ := Ψ) (A := A) (k := ar - fixed.length) σ hoc ho hd hQ₀ hM hl ht hidle hargs hQf
          hex hws hdrop hQf'
      have hidle₁ : s₁.g.CallIdle := fun r hr => hidle r (by rw [← hmk₁]; exact hr)
      have hsub : ∀ q, (if rf = true ∨ hdr.rc = 1 then single f q else 0) +
          (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0) = single f q := fun q => by
        cases rf <;> by_cases h1 : hdr.rc = 1 <;> simp [h1]
      have hle₁ : ∀ q, (if rf = true ∨ hdr.rc = 1 then single f q else 0) ≤ single f q :=
        fun q => by have := hsub q; omega
      have htk := fun q => argRefs_take_drop args (ar - fixed.length) q
      have hc := hnext spec hS n V₀ rd₀ hoc s₁ hOE
      obtain ⟨io, hio⟩ := hpost
      obtain ⟨obs, rfl⟩ := hops _ spec hS _ _ _ _ _ hio
      obtain ⟨c', p', t, hcal, htV, htrd, htm, -, hti, hP, hcont⟩ :=
        ILiftsAt.codeRunIdle hQ₀ (calleeHf_pos hM) hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h)
          hpre obs.toI g V₂ rd₂ ((hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h) hpre).1.1 obs.toI _ hio).1
          rfl
      have hret' : OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ := by rw [htV, htrd]; exact hret
      obtain ⟨σ₃, hOX, h3V, h3rd, h3hf, h3idle, h3m, hA₃⟩ := hk hcal hti hret' hP
      have hrun₃ := hA₃.of_above.ofIdle
      obtain ⟨hd₃, -⟩ := hrun₃.callMut hd hQ₀ hM
      have hl₃ := hrun₃.laidMut hd hQ₀ hM hl
      have ht₃ := hrun₃.tokensMut hd hQ₀ hM hl ht
      have hm₃ : ∀ q, σ₃.mine q + single f q + argRefs (args.take (ar - fixed.length)) q =
          σ.mine q + resultRefs g q := fun q => by
        have := hargs q; have := htk q; have := hsub q; have := hle₁ q
        rw [h3m]; simp only [RunState.resume, htm, hm, argRefs_append]; omega
      obtain ⟨c₄, p₄, u, hrun₄, huV, hurd, hum, huhf, hui, hPu⟩ := ApplyAux.nestRunIdle hQ₀ hM hops fuel σ₃
        (by rw [h3V, h3rd]; exact hrec)
        (hcont V₃ rd₃ hret' σ₃ hOX) hd₃ hl₃ ht₃ h3idle
        fun q => by
          rw [argRefs_cons_result]; have := hm₃ q; have := hargs q; have := htk q; omega
      have hA : GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧
          u₁.g.CallIdle) ∧ ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) _ _ σ u :=
        (hA₃.above_mono fun q => by
            rw [argRefs_cons_obj hfs]; have := htk q; omega).append
          (hrun₄.above_mono fun q => by
            rw [argRefs_cons_obj hfs, argRefs_cons_result]; have := hm₃ q; have := htk q; omega)
      refine ⟨_, _, u, hA, huV, hurd, fun q => ?_, by rw [huhf, h3hf], hui, hPu⟩
      have hu := hum q; have := hm₃ q; have := htk q
      rw [argRefs_cons_result] at hu
      rw [argRefs_cons_obj hfs]; omega

/-- **`lean_apply_n(f, args)` as one caller run, with its result's
word** (FORCE-WORD-BOUND): `ApplyAux.nestRun`'s run, and the result is
`f` (the scalar arm, an erased function returned) or below `addrSpace`:
`fix_args`'s fresh block (`FixArgs.result_lt`), or the code's result,
a machine word by its contract among other threads at its entry
(`ILiftsAt`'s `CodeSpec.LegalI`, whose `ICallPost` bounds a normal
return), an over-application's by recursion on the code's result.
`ApplyAux.nestRun` is its projection. -/
theorem ApplyAux.nestRunWord {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) :
    ∀ (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
      {rd' : ByteReader},
      ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')) →
      ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
      (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
      (r = f ∨ r < addrSpace) ∧ ∃ (c p : Nat → Nat) (u : RunState),
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧
        (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
        u.g.CallIdle ∧ P r u
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | fuel + 1, σ, f, args, r, V', rd', h, hdom, hd, hl, ht, hidle, hw => by
    by_cases hfs : IsScalar f
    · simp only [ApplyAux, hfs, ↓reduceIte] at h
      simp only [ApplyDom, ApplyDomP, hfs, ↓reduceIte] at hdom
      obtain ⟨rfl, hdec⟩ := h
      obtain ⟨hdom, hPd⟩ := hdom
      obtain ⟨c, u, hr, hV, hrd, hm, hmt, hh, hui, hhe, hK, hD, hdl, hra, hrv, hmk, hpd⟩ :=
        DecEach.ownRunIdle (Ψ := Ψ) (Q := Q₀) (env := OtherStep A Ψ Q hf)
        σ hdec hdom (hd.mono hQ₀) hl hidle fun q => by rw [← argRefs_cons_scalar hfs]; exact hw q
      have hrQ := (hr.anyMIdle (Qm := Q)).ofIdle
      have hc := (hrQ.callMut hd hQ₀ hM).2.2.2.1
      have hmeq : ∀ q, u.mine q + argRefs (r :: args) q = σ.mine q + resultRefs r q := fun q => by
        rw [argRefs_cons_scalar hfs]; simp only [resultRefs, hfs, not_true_eq_false, and_false,
          ↓reduceIte]; have := hm q; omega
      refine ⟨.inl rfl, c, _, u, ((hr.anyMIdle.aboveMIdle fun q => ?_).mono (fun _ _ _ _ h => ⟨h.1.1, h.2⟩)
        (fun _ _ _ _ h => h)), hV, hrd, hmeq, hh, hui,
        hPd _ _ hdec u ⟨(hrQ.callMut hd hQ₀ hM).1, hrQ.laidMut hd hQ₀ hM hl, hrQ.tokensMut hd hQ₀ hM hl ht,
          hui, hV, hrd, hmeq, hh, fun q => ?_, hK, hD, hdl, hra, hrv, hmk, hpd, hmt⟩⟩
      · have := hc q; have := hm q; rw [argRefs_cons_scalar hfs]; omega
      · rw [argRefs_cons_scalar hfs]; simp only [resultRefs, hfs, not_true_eq_false, and_false,
          ↓reduceIte]; have := hhe q; omega
    simp only [ApplyAux, hfs, ↓reduceIte] at h
    simp only [ApplyDom, ApplyDomP, hfs, ↓reduceIte] at hdom
    obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
    have hD := hdom hdr fn ar fixed ho
    have hargs : ∀ q, argRefs args q + single f q ≤ σ.mine q := fun q => by
      rw [← argRefs_cons_obj hfs]; exact hw q
    revert h hD
    generalize applyCase fixed.length ar args.length = ac
    intro h hD
    cases ac with
    | under =>
      obtain ⟨hE, hrel, hPu⟩ := hD
      have hfa := h
      simp only [FixArgs] at hfa
      obtain ⟨_, _, _, _, _, hfb, _⟩ := hfa
      have hrs : ¬ IsScalar r := fun hs => by
        have := hfb.2.2.1.2.1; unfold IsScalar at hs; omega
      obtain ⟨_, _, _, _, _, K, mt, hKS, hmt, hrun⟩ := FixArgs.ownRunIdle (Ψ := Ψ) (Q := Q₀) (env := OtherStep A Ψ Q hf) σ h
        (hE r V' rd' h) (hd.mono hQ₀) hl ht hidle hargs fun hdr' fn' ar' fixed' ho' => by
          rw [ho] at ho'; cases ho'; exact hrel
      have hrun' : GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧
          u₁.g.CallIdle) ∧ ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) _ _ σ _ :=
        hrun.anyM_aboveIdle.above_mono (fun q => by rw [argRefs_cons_obj hfs]; omega)
      have hrQ := hrun'.of_above.ofIdle
      refine ⟨.inr (FixArgs.result_lt h), _, _, _, hrun'.mono (fun _ _ _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h), rfl, rfl, ?hm, rfl, hidle,
        hPu r V' rd' h _ ⟨(hrQ.callMut hd hQ₀ hM).1, hrQ.laidMut hd hQ₀ hM hl, hrQ.tokensMut hd hQ₀ hM hl ht,
          hidle, rfl, rfl, ?hm, rfl, fun q => ?_, ⟨K, hKS, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
          funext fun b => propext ⟨fun h => ((hmt b).1 h).1, fun h => (hmt b).2 ⟨h, hd.tokens.2 b (.inl h)⟩⟩⟩⟩
      · intro q
        have := hargs q
        rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
        by_cases e : q = r
        · subst e; simp only [single_self, ↓reduceIte]; omega
        · simp only [e, ↓reduceIte, single_ne e]; omega
      · have := hargs q; have := hd.held_ge q
        rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
        by_cases e : q = r
        · subst e; simp only [single_self, ↓reduceIte]; omega
        · simp only [e, ↓reduceIte, single_ne e]; omega
    | exact =>
      obtain ⟨spec, hS, V₁, rd₁, hrel, hpre, hpost⟩ := h
      obtain ⟨⟨hex, hsh⟩, hcode⟩ := hD
      obtain ⟨s₁, hRE, hV, hrd, hm, -, hhf, hidle₁, -, -, hr₁, hdc, hlc, hk⟩ :=
        ReleaseClosure.nestRun (Ψ := Ψ) (A := A) σ hrel ho hd hQ₀ hM hl hidle hargs hex hsh
      have ht₁ := hr₁.tokensMut hd hQ₀ hM hl ht
      have hc := hcode spec hS V₁ rd₁ hrel s₁ hRE
      obtain ⟨io, hio⟩ := hpost
      obtain ⟨hioI, hseq⟩ := (hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h) hpre).1.1 io _ hio
      have hrA : r < addrSpace := by
        have hpo := ((hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h) hpre).1.2 io _ hioI).1
        simp only [ICallPost] at hpo
        exact hpo.1
      obtain ⟨c', p', t, hcal, htV, htrd, htm, -, hti, hPt⟩ :=
        ILiftsAt.codeRunSeq hQ₀ (calleeHf_pos hM) hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h) hpre
          io r V' rd' hioI hseq
      obtain ⟨hrun, hmres⟩ := hk (hcal.mono (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim)
      refine ⟨.inr hrA, _, _, _, hrun.above_mono (fun q => by rw [argRefs_cons_obj hfs]; omega), htV, htrd,
        fun q => ?_, hhf, hti, hPt⟩
      simp only [hmres, htm, argRefs_cons_obj hfs]; have := hargs q; omega
    | over rf =>
      obtain ⟨spec, hS, n, V₀, rd₀, hoc, hpre, hrest⟩ := h
      obtain ⟨hQf, hex, hws, hdrop, hQf', hnext⟩ := hD
      rcases hrest with ⟨-, e⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, hrec⟩
      · cases e
      obtain ⟨s₁, hOE, hV, hrd, hm, -, -, hmk₁, hhf, -, -, -, ht₁, -, hdc, hlc, hk⟩ :=
        OverCall.composeRun (Ψ := Ψ) (A := A) (k := ar - fixed.length) σ hoc ho hd hQ₀ hM hl ht hidle hargs hQf
          hex hws hdrop hQf'
      have hidle₁ : s₁.g.CallIdle := fun r hr => hidle r (by rw [← hmk₁]; exact hr)
      have hsub : ∀ q, (if rf = true ∨ hdr.rc = 1 then single f q else 0) +
          (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0) = single f q := fun q => by
        cases rf <;> by_cases h1 : hdr.rc = 1 <;> simp [h1]
      have hle₁ : ∀ q, (if rf = true ∨ hdr.rc = 1 then single f q else 0) ≤ single f q :=
        fun q => by have := hsub q; omega
      have htk := fun q => argRefs_take_drop args (ar - fixed.length) q
      have hc := hnext spec hS n V₀ rd₀ hoc s₁ hOE
      obtain ⟨io, hio⟩ := hpost
      obtain ⟨hioI, hseq⟩ := (hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h) hpre).1.1 io _ hio
      have hgA : g < addrSpace := by
        have hpo := ((hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h) hpre).1.2 io _ hioI).1
        simp only [ICallPost] at hpo
        exact hpo.1
      obtain ⟨c', p', t, hcal, htV, htrd, htm, -, hti, hP, hcont⟩ :=
        ILiftsAt.codeRunSeq hQ₀ (calleeHf_pos hM) hc hdc hlc ht₁ hidle₁ hV hrd rfl (fun _ h => h)
          hpre io g V₂ rd₂ hioI hseq
      have hret' : OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ := by rw [htV, htrd]; exact hret
      obtain ⟨σ₃, hOX, h3V, h3rd, h3hf, h3idle, h3m, hA₃⟩ :=
        hk (hcal.mono (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim) hti hret' hP
      have hrun₃ := hA₃.of_above
      obtain ⟨hd₃, -⟩ := hrun₃.callMut hd hQ₀ hM
      have hl₃ := hrun₃.laidMut hd hQ₀ hM hl
      have ht₃ := hrun₃.tokensMut hd hQ₀ hM hl ht
      have hm₃ : ∀ q, σ₃.mine q + single f q + argRefs (args.take (ar - fixed.length)) q =
          σ.mine q + resultRefs g q := fun q => by
        have := hargs q; have := htk q; have := hsub q; have := hle₁ q
        rw [h3m]; simp only [RunState.resume, htm, hm, argRefs_append]; omega
      obtain ⟨hrg, c₄, p₄, u, hrun₄, huV, hurd, hu', huhf, hui, hPu⟩ := ApplyAux.nestRunWord hQ₀ hM fuel σ₃
        (by rw [h3V, h3rd]; exact hrec)
        (hcont V₃ rd₃ hret' σ₃ hOX) hd₃ hl₃ ht₃ h3idle
        fun q => by
          rw [argRefs_cons_result]; have := hm₃ q; have := hargs q; have := htk q; omega
      have hA : GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
          ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) _ _ σ u :=
        (hA₃.above_mono fun q => by
            rw [argRefs_cons_obj hfs]; have := htk q; omega).append
          (hrun₄.above_mono fun q => by
            rw [argRefs_cons_obj hfs, argRefs_cons_result]; have := hm₃ q; have := htk q; omega)
      refine ⟨.inr (hrg.elim (fun e => e ▸ hgA) id), _, _, u, hA, huV, hurd, fun q => ?_, by rw [huhf, h3hf], hui,
        hPu⟩
      have hu := hu' q; have := hm₃ q; have := htk q
      rw [argRefs_cons_result] at hu
      rw [argRefs_cons_obj hfs]; omega

/-- **`lean_apply_n(f, args)` as one caller run, its codes' marks
included** (S2): `ApplyAux.nestRunIdle`'s run without the idle states
and with no premise on the codes' observations, each code's run built
from its sequential execution (`ILiftsAt.codeRunSeq`: its operations'
own steps and its marks' walks alone, no other threads' step), the
phases' as `ApplyAux.nestRunIdle`'s (`…Idle`, its idle states
dropped). -/
theorem ApplyAux.nestRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) :
    ∀ (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
      {rd' : ByteReader},
      ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')) →
      ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
      (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
      ∃ (c p : Nat → Nat) (u : RunState),
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧
        (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
        u.g.CallIdle ∧ P r u
  | fuel, σ, _, _, _, _, _, h, hdom, hd, hl, ht, hidle, hw =>
    (ApplyAux.nestRunWord hQ₀ hM fuel σ h hdom hd hl ht hidle hw).2

/-- **`lean_apply_n(f, args)` lending the caller's objects for in-place
updates** (`GRun.callMut`'s runs: the application's own steps protect
`Q₀`, the other threads' steps and the discipline `Q`, each object of
`Q` outside `Q₀` one the caller's frame holds, `hM`), returning normally
(an `.ok` outcome: an abort, of the closure's code or of the runtime, is
not covered), for codes observed as operations alone
(`CodeSpecs.OpsOnly`, S2, a permanent premise: a code whose execution
marks a lent object refutes the statement,
`tests/LeanObjectModelTests/LentMark.lean`'s `nestRunMut_marking_false`;
the general form is `ApplyAux.nestRunMutLent`). The run
`ApplyAux.nestRunIdle` gives, a whole successful application as one run
of the caller's (its code runs nested), each own step an idle call's
(so the call's own marking takes no step along it), has a trace along
which:
- every loan of the caller's live at the application's start is
  followed (`LoanTrace`, at the caller's frame, `TRun.loan`): with
  `TRun.loanOutcome`, the loaned object is live at the application's
  end, related by an `InPlaceRun`, or the loan ended at one of the run's
  own steps after which the call holds no reference to it (dropped or
  stored; for example `f` or an argument consumed by the application),
  or a marking reserves it (an object of `Q` none does: every state of
  the trace is idle, so only other threads' markings reserve, none of
  `Q`, `Discipline.reserved`; `ApplyAux.nestKept`), or a shared thunk's
  or ref's write publishes it (`OwnStepPublishes`, a shared object;
  `ApplyAux.nestKept_or_published`);
- every own step leaves the call holding all the references it held at
  the start but `f`'s and the arguments' (`σ.mine - argRefs (f :: args)`):
  the phases consume only those, a nested code only what it is passed
  (`GRun.nestAbove`);
- each object the caller lends for in-place updates (of `Q` outside
  `Q₀`) is allocated at the start and at the end, related by an
  `InPlaceRun` at the caller's frame's references to it
  (`GRun.callMutIdle`: no `LentMark`, the call not marking); the
  application may change its count, not its
  body (no phase rewrites a body, and a code's write needs a count of
  1, which the frame's reference beside the call's excludes), but the
  conclusion states only the `InPlaceRun`, which admits updates
  (`InPlaceStep`), so it is no body-preservation lemma.
The trace is the model's witness run, the one `ApplyAux.nestRun` builds
from the code runs `CodeRunsAt` supplies, which match each code call's
outcome at its end, not the steps the closure's code executed: where
along it a loan ends is the witness's, not necessarily the execution's.
-/
theorem ApplyAux.nestRunMut {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hops : CodeSpecs.OpsOnly S) (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q) :
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ (∀ x o, LoanLive hf σ x o → LoanTrace hf x o tr) ∧
      (∀ x, Q x → ¬ Q₀ x → ∃ o o', σ.g.V.heap x = some o ∧ u.g.V.heap x = some o' ∧
        InPlaceRun (hf x) o o') ∧
      ∀ st ∈ tr, st.own = true → ∀ q, σ.mine q - argRefs (f :: args) q ≤ st.post.mine q := by
  obtain ⟨c, p, u, hA, hV, hrd, hm, hh, hui, -⟩ := ApplyAux.nestRunIdle hQ₀ hM hops fuel σ h hdom hd hl ht hidle hw
  obtain ⟨tr, htrA⟩ := GRun.iff_trace.mp hA
  obtain ⟨htrI, hfl⟩ := htrA.above_posts
  have htr := htrI.idle_posts.1
  exact ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, fun _ _ hl => htr.loan hd hQ₀ hM hl,
    hA.of_above.callMutIdle hd hQ₀ hM, hfl⟩

/-- **A loan the caller keeps a reference to survives the whole
application** (`ApplyAux.nestRunMut`, `TRun.loan_kept`): an unshared
object of `Q` (a shared one may be published,
`ApplyAux.nestKept_or_published`) the call holds privately at the start
(`LoanLive`) with more
references than `f` and the arguments take (`argRefs (f :: args) x <
σ.mine x`) is live at every state of the witness's trace and at the
end, related to the start by an `InPlaceRun`, the end idle and its
frame's tokens the start's (so the end is another application's
entry): no own step gives up its
last reference (`nestRunMut`'s floor), and no marking reserves an object
of `Q` (`Discipline.reserved`, at each state of the trace,
`TRun.discipline_posts`, each own step's state idle,
`ApplyAux.nestRunIdle`, so only other threads' markings reserve). The
witness has no marking walk of the call's (its phases' runs have none,
and its code runs are lifted from the sequential observations'
operations, `ILiftsAt.codeRunIdle`), which the statement does not say
of its trace; for an object outside `Q` the loan's outcome is
`nestRunMut`'s `LoanTrace`. Its codes are observed as operations alone
(`CodeSpecs.OpsOnly`, S2, permanent: a code whose execution marks the
lent object refutes it, `LentMark.lean`'s `nestKept_marking_false`). The
general form, over a run whose own marking may mark a lent object, is
`ApplyAux.nestKeptLent` (at `Q₀`). -/
theorem ApplyAux.nestKept {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hops : CodeSpecs.OpsOnly S) (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    {x : Nat} {o : Obj} (hx : LoanLive hf σ x o) (hu : isUnshared o.1.rc = true) (hQx : Q x)
    (hk : argRefs (f :: args) x < σ.mine x) :
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ (∀ st ∈ tr, ∃ ob, LoanLive hf st.post x ob) ∧
      ∃ o', LoanLive hf u x o' ∧ InPlaceRun 0 o o' := by
  obtain ⟨c, p, u, hA, hV, hrd, hm, hh, hui, -⟩ := ApplyAux.nestRunIdle hQ₀ hM hops fuel σ h hdom hd hl ht hidle hw
  obtain ⟨tr, htrA⟩ := GRun.iff_trace.mp hA
  obtain ⟨htrI, hfl⟩ := htrA.above_posts
  obtain ⟨htr, hip⟩ := htrI.idle_posts
  have hdp := htr.discipline_posts (Ψ := Ψ) hd hQ₀ hM
  obtain ⟨hall, hend⟩ := htr.loan_kept hd hQ₀ hM hx hu fun st hst ho =>
    ⟨by have := hfl st hst ho x; omega,
      fun hr => ((hdp st hst).reserved x hr).2.1 ((hip st hst ho).not_callReserved x) hQx⟩
  exact ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, hall, hend⟩

/-- **A loan the caller keeps a reference to survives the whole
application, or the application publishes it**, for an object of `Q`
shared or not (`ApplyAux.nestKept`'s premises but `hu`,
`TRun.loan_kept_or_published`): live at every state of the witness's
trace and at the end; or live up to one of the run's own steps, which
publishes it (`OwnStepPublishes`: a shared thunk's or ref's write whose
consumed reference reaches it). Its codes are observed as operations
alone (`CodeSpecs.OpsOnly`, S2, permanent: a code whose execution marks
the lent object refutes both disjuncts, `LentMark.lean`'s
`nestKept_or_published_marking_false`); the general form is
`ApplyAux.nestKeptLent_or_published`. -/
theorem ApplyAux.nestKept_or_published {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hops : CodeSpecs.OpsOnly S) (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    {x : Nat} {o : Obj} (hx : LoanLive hf σ x o) (hQx : Q x)
    (hk : argRefs (f :: args) x < σ.mine x) :
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧
      (((∀ st ∈ tr, ∃ ob, LoanLive hf st.post x ob) ∧
          ∃ o', LoanLive hf u x o' ∧ InPlaceRun 0 o o') ∨
        ∃ (pre tail : List RunStep) (st : RunStep) (cp pp : Nat → Nat) (w : RunState) (om : Obj),
          tr = pre ++ st :: tail ∧ TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) pre cp pp σ w ∧
          OwnStepM A Ψ Q₀ Q hf st.c st.p w st.post ∧ st.own = true ∧
          (∀ st' ∈ pre, ∃ ob, LoanLive hf st'.post x ob) ∧ LoanLive hf w x om ∧
          InPlaceRun 0 o om ∧ OwnStepPublishes Q₀ hf st.c w st.post x ∧
          isUnshared om.1.rc = false) := by
  obtain ⟨c, p, u, hA, hV, hrd, hm, hh, hui, -⟩ := ApplyAux.nestRunIdle hQ₀ hM hops fuel σ h hdom hd hl ht hidle hw
  obtain ⟨tr, htrA⟩ := GRun.iff_trace.mp hA
  obtain ⟨htrI, hfl⟩ := htrA.above_posts
  obtain ⟨htr, hip⟩ := htrI.idle_posts
  have hdp := htr.discipline_posts (Ψ := Ψ) hd hQ₀ hM
  exact ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, htr.loan_kept_or_published hd hQ₀ hM hx
    fun st hst ho =>
      ⟨by have := hfl st hst ho x; omega,
        fun hr => ((hdp st hst).reserved x hr).2.1 ((hip st hst ho).not_callReserved x) hQx⟩⟩

/-- **`lean_apply_n(f, args)` lending the caller's objects for in-place
updates** (`GRun.callMut`'s runs: the application's own steps protect
`Q₀`, the other threads' steps and the discipline `Q`, each object of
`Q` outside `Q₀` one the caller's frame holds, `hM`), returning normally
(an `.ok` outcome: an abort, of the closure's code or of the runtime, is
not covered). The run `ApplyAux.nestRun` gives, a whole successful
application as one run of the caller's (its code runs nested), has a
trace along which:
- every loan of the caller's live at the application's start is
  followed (`LoanTrace`, at the caller's frame, `TRun.loan`): with
  `TRun.loanOutcome`, the loaned object is live at the application's
  end, related by an `InPlaceRun`, or the loan ended at one of the run's
  own steps after which the call holds no reference to it (dropped or
  stored; for example `f` or an argument consumed by the application),
  or a marking reserves it (an object of `Q₀` none does: the call's own
  walks check `Q₀`, every other marking `Q`, `TRun.reserved_notQ₀`;
  `ApplyAux.nestKeptLent`), or a shared thunk's
  or ref's write publishes it (`OwnStepPublishes`, a shared object;
  `ApplyAux.nestKeptLent_or_published`);
- every own step leaves the call holding all the references it held at
  the start but `f`'s and the arguments' (`σ.mine - argRefs (f :: args)`):
  the phases consume only those, a nested code only what it is passed
  (`GRun.nestAbove`);
- each object the caller lends for in-place updates (of `Q` outside
  `Q₀`) is allocated at the start and at the end, related by a
  `LentRun` at the caller's frame's references to it
  (`GRun.callMut`: `InPlaceStep`s, and the call's own marking writing
  its count to `markMtRc`'s, `LentMark`); the application may change its
  count, not its body (no phase rewrites a body, and a code's write needs
  a count of 1, which the frame's reference beside the call's excludes),
  but the conclusion states only the `LentRun`, which admits updates
  (`InPlaceStep`), so it is no body-preservation lemma.
The trace is the model's witness run, the one `ApplyAux.nestRun` builds
from the code runs `CodeRunsAt` supplies, which match each code call's
outcome at its end, not the steps the closure's code executed: where
along it a loan ends is the witness's, not necessarily the execution's.
The `LentRun` form of `ApplyAux.nestRunMut`: the same existential
witness (`ApplyAux.nestRun`'s, now the idle-call one), with a conclusion
that admits the call's own marking of a lent object (`LentMark`), the
form `GRun.callMut` gives for every run; `nestRunMut` states the
witness's `InPlaceRun`. -/
theorem ApplyAux.nestRunMutLent {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q) :
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ (∀ x o, LoanLive hf σ x o → LoanTrace hf x o tr) ∧
      (∀ x, Q x → ¬ Q₀ x → ∃ o o', σ.g.V.heap x = some o ∧ u.g.V.heap x = some o' ∧
        LentRun (hf x) o o') ∧
      ∀ st ∈ tr, st.own = true → ∀ q, σ.mine q - argRefs (f :: args) q ≤ st.post.mine q := by
  obtain ⟨c, p, u, hA, hV, hrd, hm, hh, hui, -⟩ := ApplyAux.nestRun hQ₀ hM fuel σ h hdom hd hl ht hidle hw
  obtain ⟨tr, htrA⟩ := GRun.iff_trace.mp hA
  obtain ⟨htr, hfl⟩ := htrA.above_posts
  exact ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, fun _ _ hl => htr.loan hd hQ₀ hM hl,
    (hA.of_above.callMut hd hQ₀ hM).2.2.2.2.2, hfl⟩

/-- **A loan the caller keeps a reference to survives the whole
application** (`ApplyAux.nestRunMutLent`, `TRun.loan_kept`): an unshared
object of `Q₀` (a shared one may be published,
`ApplyAux.nestKeptLent_or_published`) the call holds privately at the start
(`LoanLive`) with more
references than `f` and the arguments take (`argRefs (f :: args) x <
σ.mine x`) is live at every state of the witness's trace and at the
end, related to the start by an `InPlaceRun`, the end idle and its
frame's tokens the start's (so the end is another application's
entry): no own step gives up its
last reference (`nestRunMutLent`'s floor), and no marking reserves an object
of `Q₀` (`TRun.reserved_notQ₀`, at each state of the trace). An object
outside `Q₀` is not covered: the statement is about a run of `OwnStepM A
Ψ Q₀ Q hf`, whose own marking walks check `Q₀` alone and so may reserve
such an object (an object of `Q \ Q₀` among them, `LentMark`). The witness
built here (`ApplyAux.nestRun`) takes a code's marking walks where its
execution marks (`ILiftsAt.codeRunSeq`), its phases' runs none; for such
an object the loan's outcome is `nestRunMutLent`'s `LoanTrace`.
The `Q₀` form of `ApplyAux.nestKept`: the same existential witness, with
a premise (`Q₀ x`) under which its proof route holds of every own run at
`(Q₀, Q)` (`TRun.reserved_notQ₀`), not only of the idle-call one. -/
theorem ApplyAux.nestKeptLent {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    {x : Nat} {o : Obj} (hx : LoanLive hf σ x o) (hu : isUnshared o.1.rc = true) (hQx : Q₀ x)
    (hk : argRefs (f :: args) x < σ.mine x) :
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ (∀ st ∈ tr, ∃ ob, LoanLive hf st.post x ob) ∧
      ∃ o', LoanLive hf u x o' ∧ InPlaceRun 0 o o' := by
  obtain ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, -, -, hfl⟩ :=
    ApplyAux.nestRunMutLent (Ψ := Ψ) hQ₀ hM fuel σ h hdom hd hl ht hidle hw
  have hdp := htr.reserved_notQ₀ (Ψ := Ψ) hd hQ₀ hM fun _ ⟨r, hr, hb, _⟩ => by
    rw [hidle r hr] at hb; cases hb
  obtain ⟨hall, hend⟩ := htr.loan_kept hd hQ₀ hM hx hu fun st hst ho =>
    ⟨by have := hfl st hst ho x; omega, fun hr => hdp st hst x hr hQx⟩
  exact ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, hall, hend⟩

/-- **A loan the caller keeps a reference to survives the whole
application, or the application publishes it**, for an object of `Q₀`
shared or not (`ApplyAux.nestKeptLent`'s premises but `hu`,
`TRun.loan_kept_or_published`): live at every state of the witness's
trace and at the end; or live up to one of the run's own steps, which
publishes it (`OwnStepPublishes`: a shared thunk's or ref's write whose
consumed reference reaches it).
The `Q₀` form of `ApplyAux.nestKept_or_published`: the same existential
witness, with a premise (`Q₀ x`) under which its proof route holds of
every own run at `(Q₀, Q)` (`TRun.reserved_notQ₀`). -/
theorem ApplyAux.nestKeptLent_or_published {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    {x : Nat} {o : Obj} (hx : LoanLive hf σ x o) (hQx : Q₀ x)
    (hk : argRefs (f :: args) x < σ.mine x) :
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧
      (((∀ st ∈ tr, ∃ ob, LoanLive hf st.post x ob) ∧
          ∃ o', LoanLive hf u x o' ∧ InPlaceRun 0 o o') ∨
        ∃ (pre tail : List RunStep) (st : RunStep) (cp pp : Nat → Nat) (w : RunState) (om : Obj),
          tr = pre ++ st :: tail ∧ TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) pre cp pp σ w ∧
          OwnStepM A Ψ Q₀ Q hf st.c st.p w st.post ∧ st.own = true ∧
          (∀ st' ∈ pre, ∃ ob, LoanLive hf st'.post x ob) ∧ LoanLive hf w x om ∧
          InPlaceRun 0 o om ∧ OwnStepPublishes Q₀ hf st.c w st.post x ∧
          isUnshared om.1.rc = false) := by
  obtain ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, -, -, hfl⟩ :=
    ApplyAux.nestRunMutLent (Ψ := Ψ) hQ₀ hM fuel σ h hdom hd hl ht hidle hw
  have hdp := htr.reserved_notQ₀ (Ψ := Ψ) hd hQ₀ hM fun _ ⟨r, hr, hb, _⟩ => by
    rw [hidle r hr] at hb; cases hb
  exact ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, htr.loan_kept_or_published hd hQ₀ hM hx
    fun st hst ho =>
      ⟨by have := hfl st hst ho x; omega, fun hr => hdp st hst x hr hQx⟩⟩

/-- **The caller's loans across `lean_apply_n(f, args)`**
(`ApplyAux.nestRunMut` lending nothing for in-place updates, `Q₀ = Q`),
its end idle (`ApplyAux.nestRun`). -/
theorem ApplyAux.nestLoan {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop} {E : RuntimeEnv A}
    (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q) :
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ ∀ x o, LoanLive hf σ x o → LoanTrace hf x o tr := by
  obtain ⟨c, p, u, hrun, hV, hrd, hm, hh, hui, -⟩ :=
    ApplyAux.nestRun (fun _ h => h) (fun _ h h' => absurd h h') fuel σ h hdom hd hl ht hidle hw
  obtain ⟨tr, htr, hlt⟩ := hrun.of_above.loan hd (fun _ h => h) fun _ h h' => absurd h h'
  exact ⟨tr, c, p, u, htr, hV, hrd, hm, hh, hui, hlt⟩

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.frameBody` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.frameBody : type_of% @OtherStep.frameBody := @OtherStep.frameBody

/-- `CodeLiftsAt.codeRunsAt` under the dot name of `CodeLiftsAtP`, at `P = ⊥`. -/
theorem CodeLiftsAtP.codeRunsAt : type_of% @CodeLiftsAt.codeRunsAt := @CodeLiftsAt.codeRunsAt

/-- `CodeLiftsAt.iLiftsAt` under the dot name of `CodeLiftsAtP`, at `P = ⊥`. -/
theorem CodeLiftsAtP.iLiftsAt : type_of% @CodeLiftsAt.iLiftsAt := @CodeLiftsAt.iLiftsAt

end LeanObjectModel
